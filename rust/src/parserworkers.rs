//! Project-local native parsers. The blocking pipe exchange has one deadline
//! covering both a full stdin pipe and a large AST response.
use crate::diagnostic::{Error, Result};
use std::{
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{mpsc, Arc, Mutex},
    thread::{self, JoinHandle},
    time::Duration,
};

#[derive(Clone, Default)]
pub struct ParserWorkers(Arc<Mutex<Vec<Worker>>>);

type Reply = (bool, Vec<u8>);
struct Request {
    args: String,
    source: Vec<u8>,
    reply: mpsc::Sender<io::Result<Reply>>,
}

struct Worker {
    executable: PathBuf,
    child: Child,
    requests: Option<mpsc::Sender<Request>>,
    io: Option<JoinHandle<()>>,
    errors: Option<JoinHandle<Vec<u8>>>,
}

fn exchange(
    input: &mut impl Write,
    output: &mut impl Read,
    request: &Request,
) -> io::Result<Reply> {
    let mut header = [0u8; 16];
    header[..8].copy_from_slice(&(request.args.len() as u64).to_le_bytes());
    header[8..].copy_from_slice(&(request.source.len() as u64).to_le_bytes());
    input.write_all(&header)?;
    input.write_all(request.args.as_bytes())?;
    input.write_all(&request.source)?;
    input.flush()?;
    output.read_exact(&mut header)?;
    let len = u64::from_le_bytes(header[..8].try_into().unwrap());
    let status = u64::from_le_bytes(header[8..].try_into().unwrap());
    if status > 1 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid parser response",
        ));
    }
    let mut bytes = Vec::new();
    output.take(len).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != len {
        return Err(io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "incomplete parser response",
        ));
    }
    Ok((status == 0, bytes))
}

impl Worker {
    fn start(executable: &Path) -> io::Result<Self> {
        let mut command = Command::new(executable);
        command
            .arg("--worker-v1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = crate::platform_io::retry_sharing(|| command.spawn())?;
        let mut stdin = child.stdin.take().unwrap();
        let mut stdout = child.stdout.take().unwrap();
        let mut stderr = child.stderr.take().unwrap();
        let (requests, rx) = mpsc::channel::<Request>();
        let io = thread::spawn(move || {
            for request in rx {
                let result = exchange(&mut stdin, &mut stdout, &request);
                let failed = result.is_err();
                if request.reply.send(result).is_err() || failed {
                    break;
                }
            }
        });
        let errors = thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = (&mut stderr).take(8192).read_to_end(&mut bytes);
            let _ = io::copy(&mut stderr, &mut io::sink());
            bytes
        });
        crate::profile::count("parser.processes", 1);
        Ok(Self {
            executable: executable.into(),
            child,
            requests: Some(requests),
            io: Some(io),
            errors: Some(errors),
        })
    }
    fn stop(&mut self) -> Vec<u8> {
        self.requests.take();
        let _ = self.child.kill();
        let _ = self.child.wait();
        if let Some(io) = self.io.take() {
            let _ = io.join();
        }
        self.errors
            .take()
            .and_then(|errors| errors.join().ok())
            .unwrap_or_default()
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        if self.requests.is_some() {
            self.stop();
        }
    }
}

impl ParserWorkers {
    pub(super) fn parse(
        &self,
        executable: &Path,
        args: &[String],
        source: Vec<u8>,
    ) -> Result<Reply> {
        let idle = {
            let mut workers = self.0.lock().unwrap();
            workers
                .iter()
                .position(|w| w.executable == executable)
                .map(|i| workers.swap_remove(i))
        };
        let mut worker = match idle {
            Some(worker) => worker,
            None => Worker::start(executable)?,
        };
        let (reply, response) = mpsc::channel();
        let request = Request {
            args: args.join("\0"),
            source,
            reply,
        };
        if worker.requests.as_ref().unwrap().send(request).is_err() {
            return Err(Error::new(format!(
                "parser stopped before reading {}",
                args[0]
            )));
        }
        crate::profile::count("parser.worker_requests", 1);
        match response.recv_timeout(Duration::from_secs(30)) {
            Ok(Ok(reply)) => {
                self.0.lock().unwrap().push(worker);
                Ok(reply)
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                Err(Error::new(format!("parser timed out: {}", args[0])))
            }
            failure => {
                let message = match failure {
                    Ok(Err(error)) => error.to_string(),
                    _ => "parser worker stopped".into(),
                };
                let errors = worker.stop();
                Err(Error::new(format!(
                    "parser failed for {}: {message}. {}",
                    args[0],
                    String::from_utf8_lossy(&errors).trim()
                )))
            }
        }
    }
}
