"""Trace the actual proof roots and inventory what still needs an instance.

A dependency is evidence of use only. It cannot discharge any premise.
The whole-language root does not exist yet. Keep its obligations separate
from those of each scoped theorem, even if all of its binders are closed.
"""
if __package__:
    from . import translation_boundary as boundary
else:
    import translation_boundary as boundary

require = boundary.require

# Exhaustively classify the outer telescope, including function-valued and
# implicit arguments. Premises hidden under definitions remain review items.
ROOTS = {
    'ThorC1ScanBoundary.fromRequest': {'parameters': 'r h argv dirs w'},
    'ThorC1ScanBoundary.file': {'parameters': 'raw'},
    'ThorC1ScanBoundary.Physical.agreement': {'parameters': 'img e forced'},
    'ThorC1ScanBoundary.scannerLaws': {},
    'ThorC1ScanBoundary.Prologue.requiresEvents': {'parameters': 'f'},
    'ThorC1ScanBoundary.Surface.increment': {'parameters': 'thor previous s'},
    'ThorC1ScanBoundary.requiresMode': {'parameters': 'prev pos f'},
    'ThorC15Driver.fromRequest': {'parameters': 'r h argv dirs w'},
    'ThorC15Driver.linked': {'parameters': 'img root flags obs', 'observation': 'got'},
    'ThorC15Driver.decisions': {},
    'ThorC15Lookup.lookupExact': {'parameters': 'src c f p i name', 'domain': 'valid site'},
    'ThorC15Bind.resolved': {'parameters': 'c p site'},
    'ThorC15Cursor.correspondence': {'parameters': 'pos xs as', 'domain': 'width'},
    'ThorC15Digits.correspondence': {'parameters': 'pos xs'},
    'ThorC1Driver.composition': {'parameters': 'r img h'},
    'ThorC1Driver.fromRequest': {'parameters': 'r h argv dirs w'},
    'ThorC1Driver.observed': {'parameters': 'r img h m a b', 'observation': 'ok'},
    'ThorC1Driver.delivered': {'parameters': 'r img h m', 'observation': 'ok'},
    'ThorC1Bindings.checked': {'parameters': 'img root flags obs'},
    'ThorParsedDelivery.independent': {'parameters': 'r img h'},
    'ThorParsedDelivery.rejected': {'parameters': 'r img h d'},
    'ThorParsedDelivery.installed': {'parameters': 'r img h m', 'observation': 'ok'},
    'ThorParsedBehavior.project': {'parameters': 'r img h m rt lib', 'observation': 'ok'},
    'ThorParsedFast.decision': {'parameters': 'r src'},
    'ThorParsedTotal.selected': {'parameters': 'r img h s', 'observation': 'ok'},
    'ThorParsedTotal.staged': {'parameters': 'r img h s', 'observation': 'ok'},
    'ThorParsedTotal.reviewed': {'parameters': 'r img h s', 'observation': 'ok'},
    'ThorParsedTotal.decision': {'parameters': 'r img h'},
    'ThorParsedTotal.Payload.decision': {'parameters': 'src i'},
    'ThorParsedTotal.composition': {'parameters': 'task'},
    'ThorParsedBlueprint.retains': {'parameters': 'x ds vs'},
    'ThorParsedRecipe.keys': {'parameters': 's root name p', 'observation': 'ok'},
    'ThorParsedRecipe.assembly': {'parameters': 's root name'},
    'ThorParsedReadback.fresh': {'parameters': 'img root flags fuel limit o name p', 'observation': 'ok'},
    'ThorParsedReadback.execution': {'parameters': 's img root flags fuel limit o name m rt lib w', 'observation': 'ok'},
    'ThorParsedPayload.exactBytes': {'parameters': 'bs j', 'observation': 'got'},
    'ThorParsedPayload.value': {'parameters': 'src i bs r', 'observation': 'ok'},
    'ThorParsedSpans.span': {'parameters': 'file bs i j xs tape', 'observation': 'ok'},
    'ThorParsedPublication.only': {'parameters': 's m n', 'observation': 'left right'},
    'ThorParsedPublication.required': {'parameters': 's m cfg', 'observation': 'ok'},
    'ThorParsedPublication.reproducible': {'parameters': 'img root flags fuel limit o h'},
    'ThorParsedLibrary.same': {'parameters': 'rt r j xs'},
    'ThorParsedLibrary.publication': {'parameters': 'r x v', 'observation': 'ok'},
    'ThorParsedLibrary.ordered': {'parameters': 'r workers n log xs', 'observation': 'chosen trace'},
    'ThorParsedHelpers.generated': {'parameters': 'r raw i'},
    'ThorParsedHelpers.owned': {'parameters': 'r raw i xs v s', 'observation': 'got', 'domain': 'before'},
    'ThorParsedLift.keeps': {'parameters': 'w es world entries', 'observation': 'h'},
    'ThorParsedCalls.executable': {'parameters': 'i c p', 'observation': 'ok'},
    'ThorParsedCalls.origin': {'parameters': 'ctx es p i v', 'observation': 'read'},
    'ThorParsedClosed.incoming': {'parameters': 'limit w es pureFn d e slot', 'observation': 'ok'},
    'ThorParsedClosed.reaches': {'parameters': 'limit w es e v exit xs o',
         'observation': 'ok useSite run normal reaches'},
    'ThorParsedLink.complete': {'parameters': 'js xs ys', 'observation': 'ok'},
    'ThorParsedLink.replay': {'parameters': 'img root flags fuel limit o h'},
    'ThorParsedLink.checked': {'parameters': 'native img root flags fuel limit o h s', 'observation': 'ok'},
    'ThorParsedLink.specialization': {'parameters': 's e i v', 'observation': 'hit'},
    'ThorParsedInvocation.linked': {'parameters': 'img root flags fuel limit o h name ds c', 'observation': 'ok'},
    'ThorParsedInvocation.agreement': {'parameters': 'img root flags fuel limit o h name rt lib w'},
    'ThorParsedInvocation.allDepths': {'parameters': 'img root flags fuel limit o h name rt lib w t', 'observation': 'ok'},
    'ThorParsedDispatch.destination': {'parameters': 'ctx es p e u i c', 'observation': 'hit'},
    'ThorParsedDispatch.callback': {'parameters': 'p ctx v i c', 'observation': 'hit'},
    'ThorParsedDispatch.nilTrap': {'parameters': 'c t rt lib ds n m xs w', 'observation': 'empty'},
    'ThorParsedOperand.selected': {'parameters': 'u vars n x', 'observation': 'hit'},
    'ThorParsedWrite.installed': {'parameters': 'ctx base slots vars vs ds', 'observation': 'ok'},
    'ThorParsedWrite.localScope': {'parameters': 'ctx vars i base after init run', 'observation': 'ok'},
    'ThorParsedControl.suffix': {'parameters': 'ctx fuel i is vars base labels locals r', 'observation': 'ok'},
    'ThorParsedRegion.pending': {'parameters': 's p rt lib ds l n frame env depth fs w', 'observation': 'ok'},
    'ThorParsedRegion.nested': {'parameters': 's p rt lib ds l n frame env w', 'observation': 'ok'},
    'ThorParsedFrame.field': {'parameters': 'abi w depth slots answer', 'observation': 'ok'},
    'ThorParsedFrame.input': {'parameters': 'img root flags fuel limit w fs es e abi k ids slots r',
         'observation': 'derived mem done'},
    'ThorParsedFrame.project': {'parameters': 'img root flags fuel limit'},
    'ThorParsedHeap.subview': {'parameters': 'v i n w a', 'observation': 'ok'},
    'ThorParsedHeap.cell': {'parameters': 'v ys b j'},
    'ThorParsedHeap.replaced': {'parameters': 's owner t v ys w', 'observation': 'ok', 'domain': 'slot generation'},
    'ThorParsedHeap.failed': {'parameters': 'native s rest'},
    'ThorParsedAllocation.entered': {'parameters': 's f args', 'domain': 'ok len'},
    'ThorParsedStorage.same': {'parameters': 'img root flags fuel limit o h'},
    'ThorParsedStorage.constructor': {'parameters': 'img root flags fuel limit o h xs vs site value s',
         'observation': 'ok ready',
         'domain': 'live'},
    'ThorParsedStorage.exit': {'parameters': 'ops s r vs t first', 'observation': 'ran out done'},
    'ThorParsedStorage.notOwner': {'parameters': 's v children rest first native'},
    'ThorParsedStorage.destroyed': {'parameters': 's v alias w', 'domain': 'same'},
    'ThorParsedPure.returned': {'parameters': 'u proc ret', 'observation': 'ok'},
    'ThorParsedConstant.closed': {'parameters': 'c t'},
    'ThorParsedJobs.dependencies': {'parameters': 'c p o f u i spec req const blocked k r',
         'observation': 'made ok used'},
    'ThorParsedJobs.distinct': {'parameters': 'c p o f u i x y req const blocked k l',
         'observation': 'a b',
         'domain': 'other'},
    'ThorParsedDemand.instanceAt': {'parameters': 'es n e i', 'observation': 'pos home'},
    'ThorParsedDemand.ordered': {'parameters': 'c p o es w', 'observation': 'ok'},
    'ThorParsedHost.program': {'parameters': 'img root flags fuel limit o h'},
    'ThorParsedHost.stop': {'parameters': 'j o why c p tail', 'observation': 'start event'},
    'ThorParsedMaterial.available': {'parameters': 'img root flags fuel limit o h vs site out', 'observation': 'ok hit'},
    'ThorParsedChecks.imported': {'parameters': 'c p f a i j d x', 'observation': 'found', 'domain': 'lt other'},
    'ThorParsedSurface.provenance': {'parameters': 'c f h ds r', 'observation': 'active done mem'},
    'ThorParsedPermission.alias': {'parameters': 'f u d vs x i', 'observation': 'writable rhs len slot named storage'},
    'ThorParsedPermission.frozen': {'parameters': 'c p f u i j d x v', 'observation': 'found fromFile lock'},
    'ThorParsedReview.mandatory': {'parameters': 'd ds', 'observation': 'hit'},
    'ThorParsedMandatory.admitted': {'parameters': 'img root flags fuel limit'},
    'ThorParsedMandatory.allExits': {'parameters': 'c p f src a n', 'observation': 'yes pos mem on pureBody'},
    'ThorParsedMandatory.contracts': {'parameters': 'c p f src a n', 'observation': 'yes pos mem on mark'},
    'ThorParsedMandatory.references': {'parameters': 'c p f src a n j d x v',
         'observation': 'yes pos mem on kind useSite dest fromFile contract'},
    'ThorParsedMandatory.reachable': {'parameters': 'limit es e v exit xs o',
         'observation': 'ok useSite run normal reaches'},
    'ThorParsedTransfer.verified': {'parameters': 'c p f u call h zs', 'observation': 'ok'},
    'ThorParsedTransfer.continuations': {'parameters': 'c p f u stmt', 'observation': 'ok'},
    'ThorParsedFit.call': {
        'parameters': 'img root flags fuel limit w fs es e u', 'observation': 'ok mem hit'},
    'ThorParsedFit.indirect': {
        'parameters': 'img root flags fuel limit w fs es e v', 'observation': 'ok mem hit'},
    'ThorParsedFit.replay': {'parameters': 'img root flags fuel limit r x y', 'observation': 'ok'},
    'ThorParsedTrace.reference': {
        'parameters': 'img root flags fuel limit w fs es e ref', 'observation': 'ok mem use'},
    'ThorParsedGraph.exact': {'parameters': 'img root flags fuel limit w fs es', 'observation': 'ok'},
    'ThorParsedTypes.results': {'parameters': 'img root flags fuel limit w fs es e', 'observation': 'ok mem'},
    'ThorParsedTypes.defaults': {'parameters': 'img root flags fuel limit w fs es e', 'observation': 'ok mem'},
    'ThorParsedOverloads.tie': {'parameters': 'w d k call target x y', 'domain': 'look a b ne'},
    'ThorParsedTargets.origin': {'parameters': 'c fs loc dest', 'observation': 'loaded ok'},
    'ThorParsedProgram.expression': {
        'parameters': 'W c f i h a e s', 'observation': 'pos seen hi'},
    'ThorParsedProgram.procedure': {
        'parameters': 'c f h a site state d', 'observation': 'pos seen found'},
    'ThorParsedLocal.parts': {'parameters': 'n children d', 'observation': 'ok'},
    'ThorParsedLocal.abrupt': {'parameters': 'W a s d slots w r', 'observation': 'ok'},
    'ThorParsedPlan.exhaustive': {},
    'ThorOccurrenceReceipt.occurrence': {'parameters': 'c f i h a r', 'observation': 'slot seen atRow'},
    'ThorOccurrenceReceipt.indexed': {'parameters': 'c f h a', 'observation': 'slot seen'},
    'ThorOccurrenceReceipt.admitted': {'parameters': 'a x', 'domain': 'ok', 'observation': 'hit'},
    'ThorOccurrenceReceipt.onlyLive': {'parameters': 'a'},
    'ThorOccurrenceRoles.located': {'parameters': 'w f i', 'observation': 'h'},
    'ThorOccurrenceChoice.first': {'parameters': 'flags xs', 'observation': 'h'},
    'ThorOccurrenceProject.comment': {'parameters': 'src r kids', 'observation': 'h'},
    'ThorCompositeDelivery.strict': {
        'parameters': 'img tag fs ns ctx n cfg', 'observation': 'yes',
    },
    'ThorCompositeDelivery.admission': {'parameters': 'img tag fs ns'},
    'ThorCompositePublication.delivered': {'parameters': 'n c s', 'domain': 'ok'},
    'ThorCompositePublication.located': {
        'parameters': 'cfg img files root flags fuel limit depth user generated view dir file part out ss ms a b label origin order x',
        'observation': 'names fileIn rows mark ok',
    },
    'ThorCompositeEvidence.whole': {'parameters': 'n c s', 'domain': 'ok'},
    'ThorCompositeBehavior.correct': {'parameters': 'n'},
    'ThorCompositeBehavior.composition': {'parameters': 'n c s', 'domain': 'h'},
    'ThorCompositeBehavior.rejection': {'parameters': 'n c s'},
    'ThorCompositeBehavior.reuse': {'parameters': 'n c s h pool'},
    'ThorCompositeMachine.allLevels': {'parameters': 'ctx n'},
    'ThorCompositeStorage.stores': {'parameters': 'b w'},
    'ThorCompositeStage.replay': {'parameters': 'r h'},
    'ThorCompositeProject.installed': {'parameters': 'w s i ds c xs spec k', 'domain': 'h addr'},
    'ThorCompositePrint.bytes': {'parameters': 'raw order x rt c', 'domain': 'ok'},
    'ThorCompositeClients.declaration': {
        'parameters': 'n A i c u l d env api input ds child w k start pre ts tok tail it sep o batch past s rt fs zero ambient capture world',
        'domain': 'inputAt on atDecl src dec stop ad ops all',
    },
    'ThorGrammarClosure.files': {'parameters': 'c fs'},
    'ThorGrammarClosure.packet': {'parameters': 'src w', 'domain': 'valid'},
    'ThorGrammarClosure.bytes': {
        'parameters': 'cfg testing forced name key d bucket enable arena actions out',
        'domain': 'fits ok',
    },
    'ThorGrammarClosure.wholeFile': {'parameters': 'c h t'},
    'ThorGrammarCoverage.routes': {'parameters': 'a k cs c', 'domain': 'source notRule hit hc'},
    'ThorGrammarProject.choices': {'parameters': 'xs'},
    'ThorGrammarSource.reader': {
        'parameters': 'cfg testing forced name key tags p observed d bucket enable arena actions',
        'domain': 'fits tree positions ok',
    },
    'ThorBoundary.viaCheck': {
        'parameters': 'S T C I A O src dst Evidence check translate',
        'proof': 'sound covered',
    },
    'ThorScalarDriver.production': {
        'parameters': 'w World other',
        'environment': 'width',
    },
    'ThorJoinPilot.ordinaryFile': {
        'parameters': 'w world base name dir s W history key d o fallback',
        'environment': 'width binds reads',
        'domain': 'word ok',
    },
    'ThorSharedRoute.transfer': {
        'parameters': 'lib f w d salt W es slot h',
        'environment': 'files managed freshName',
        'domain': 'valid size',
        'implementation_proof': 'checked',
    },
    'ThorFamilyWire.parsed': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyReader.total': {
        'parameters': 'lib f name',
        'domain': 'ok mode',
    },
    'ThorFamilyFrontend.equivalent': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyFrontend.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
        'implementation_proof': 'semantics',
    },
    'ThorFamilySelection.opened': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyAnswers.complete': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilySchedule.exactTrace': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilySchedule.both': {
        'parameters': 'lib f a b w ns p',
        'domain': 'ok',
        'observation': 'verified',
    },
    'ThorFamilyResolution.equivalent': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyResolution.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
        'implementation_proof': 'semantics',
    },
    'ThorFamilyReach.budget': {
        'parameters': 'lib f fuel',
        'domain': 'ok',
    },
    'ThorFamilyReach.reachable': {
        'parameters': 'lib f k',
        'domain': 'ok',
    },
    'ThorFamilyGraph.discovered': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyGraph.derive': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyReport.witnessed': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyGraph.equivalent': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyGraph.accepted': {
        'parameters': 'lib f report w ns',
        'domain': 'ok',
        'observation': 'pass',
    },
    'ThorFamilyGraph.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
        'implementation_proof': 'semantics',
    },
    'ThorFamilyLinks.scalar': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyLinks.empty': {
        'parameters': 'f',
        'domain': 'ok',
    },
    'ThorFamilyCoherence.holds': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyCoherence.verified': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyCoherence.unique': {
        'parameters': 'lib f a b',
        'domain': 'ok',
    },
    'ThorFamilyCoherence.derive': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyCoherence.equivalent': {
        'parameters': 'lib f',
        'domain': 'ok',
    },
    'ThorFamilyCoherence.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
        'implementation_proof': 'semantics',
    },
    'ThorFamilyRequests.exactList': {'parameters': 'lib f', 'domain': 'ok'},
    'ThorFamilyReviewBody.immutable': {'parameters': 'lib f r', 'domain': 'ok member'},
    'ThorFamilyReviewBody.projected': {'parameters': 'lib f', 'domain': 'ok'},
    'ThorFamilyReviewBody.closed': {'parameters': 'lib f', 'domain': 'ok'},
    'ThorFamilyReview.fromBytes': {'parameters': 'lib f', 'domain': 'ok'},
    'ThorFamilyFull.tree': {'parameters': 'lib f', 'domain': 'ok'},
    'ThorFamilyFull.matchesPlan': {'parameters': 'lib f', 'domain': 'ok size'},
    'ThorFamilyReviewChain.rejectCall': {
        'parameters': 'u i b d v', 'domain': 'body stmt decl values call',
    },
    'ThorFamilyFull.sameBuild': {
        'parameters': 'lib f w salt es slot d', 'domain': 'ok size', 'environment': 'files',
    },
    'ThorFamilyFull.transfer': {
        'parameters': 'lib f w d salt W es slot h', 'domain': 'ok size',
        'environment': 'files managed freshName',
    },
    'ThorFamilyFull.correct': {
        'parameters': 'd salt W w es slot', 'environment': 'managed freshName',
    },
    'ThorFamilyFull.replay_iff': {
        'parameters': 'lib f salt w d es slot raw args', 'domain': 'ok size',
        'environment': 'files freshName',
    },
    'ThorFamilyFull.sameReplay': {'parameters': 'lib salt s raw args'},
    'ThorHandoffPrefix.fresh': {'parameters':'digest raw'},
    'ThorHandoffProgram.recognized': {'parameters':'lib digest raw out'},
    'ThorHandoffAgreement.active': {'parameters':'lib f digest actual', 'domain':'ok size'},
    'ThorHandoffAgreement.sound': {'parameters':'lib digest s actual', 'observation':'pass'},
    'ThorHandoffAgreement.correspondence': {
        'parameters':'lib f w d digest es slot actual', 'domain':'ok size', 'environment':'files managed'},
    'ThorHandoffAgreement.preserves': {
        'parameters':'lib f digest actual result W h', 'domain':'ok size', 'observation':'pass'},
    'ThorHandoffNative.selected': {'parameters':'lib digest s'},
    'ThorHandoffNative.checked': {'parameters':'lib retry s out a'},
    'ThorHandoffNative.first': {'parameters':'lib digest s actual'},
    'ThorHandoffNative.production': {
        'parameters':'lib f w d digest es slot actual result', 'domain':'ok size', 'environment':'files managed'},
    'ThorHandoffNative.retries': {
        'parameters':'lib f w d digest es slot actual', 'domain':'ok size', 'environment':'files managed'},
    'ThorHandoffInstalled.unique': {
        'parameters':'lib f w d digest es slot W h', 'domain':'ok size', 'environment':'files managed'},
    'ThorHandoffInstalled.installedPrograms': {},
    'ThorHandoffFiles.directory': {
        'parameters':'lib f w d entries digest es slot W h',
        'domain':'ok size', 'environment':'files managed one'},
    'ThorHandoffFiles.launch_iff': {
        'parameters':'lib f w d digest es slot xs c ys', 'domain':'ok size', 'environment':'files managed'},
    'ThorFamilyPacket.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
        'implementation_proof': 'frontend',
    },
    'ThorFamilyPacket.replay_factor': {
        'parameters': 'lib salt s raw args',
    },
    'ThorFamilyPacket.replay_iff': {
        'parameters': 'lib u salt w d es slot raw args',
        'domain': 'ok size',
        'implementation_proof': 'facts',
        'environment': 'files freshName',
    },
    'ThorFamily.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
    },
    'ThorFamily.edits': {
        'parameters': 'lib f',
        'domain': 'ok size',
    },
    'ThorFamily.replay_iff': {
        'parameters': 'lib f salt w d es slot raw args',
        'domain': 'ok size',
        'environment': 'files freshName',
    },
    'ThorFamily.transfer': {
        'parameters': 'lib f w d salt W es slot h',
        'domain': 'ok size',
        'implementation_proof': 'agreement',
        'environment': 'files managed freshName',
    },
    'ThorSharedPilot.correct': {
        'parameters': 'd salt W w es slot',
        'environment': 'managed freshName',
    },
    'ThorSharedPilot.replay_iff': {
        'parameters': 'lib salt w d es slot raw args',
        'environment': 'files freshName',
    },
    'ThorSharedPilot.ordinary': {
        'parameters': 'lib w d salt W es slot h',
        'environment': 'files managed freshName',
    },
    'ThorSharedPilot.observation': {
        'parameters': 'lib salt s raw W h',
        'observation': 'ok',
    },
    'ThorSharedPilot.replayed': {
        'parameters': 'lib salt s raw args w d W es slot h',
        'observation': 'ok',
        'environment': 'files managed',
    },
    'ThorJoinBoundary.composition': {
        'parameters': 'S E es i k w d cert only strict warnings',
        'configuration': 'requests dirs config scope',
        'implementation': 'render write validate atom op skip release rt',
        'witnesses': 'img origin fs aux opts seen c dir file x raw ss ms a b kind site last win',
        'availability': 'built start',
        'publication': 'nd listing good',
        'occurrence': 'member rows mark',
        'retry': 'again',
        'serialization': 'writes',
    },
}
PROPOSITIONS = {'proof','environment','domain','implementation_proof','availability','publication',
                'occurrence','retry','serialization','observation'}

# Claims about *all* admitted executions. Do not confuse coverage of the
# scalar instance with retirement of the generic handler requirement.
DUTIES = {
    '8.13a': 'intent.grammar selection.request selection.files selection.guards selection.sdk '
             'syntax.bytes syntax.edits syntax.packet syntax.events syntax.arena',
    '8.13b': 'intent.behavior binding.names binding.calls binding.callbacks types.layout types.values '
             'types.storage static.local static.effects static.contracts host.demand host.execution '
             'host.material dispatch.all dispatch.local dispatch.expressions dispatch.places dispatch.flow '
             'dispatch.calls dispatch.scalar runtime.ownership runtime.format runtime.numeric '
             'runtime.collections runtime.libraries workers.schedule workers.shared printing.text '
             'printing.names printing.origins',
    '8.13c': 'intent.availability static.diagnostics cache.front cache.host cache.storage '
             'delivery.outputs delivery.handoff',
    'companions': 'static.companions',
    'evidence': 'adapter.observations audit.inventory',
    'external': 'logic.kernel toolchain.execution platform.environment native.operations',
}


def partition(groups, keys, where):
    assigned = {}
    for group, names in groups.items():
        for name in names.split():
            require(name not in assigned, f'{where}: duplicate {name}')
            assigned[name] = group
    require(set(assigned) == set(keys), f'{where}: unclassified or stale {sorted(set(assigned)^set(keys))}')
    return assigned


# This is a regression guard, not a proof that every dependency is used
# appropriately. Check declarations, not the import list. Scalar grammar,
# arithmetic and source/target meanings are intentionally reused.
SHARED = {
    'ThorJoinShared.withFile', 'ThorSemanticBoundary.derive', 'ThorSemanticProgram.scan',
    'ThorSemanticArithmetic.plan', 'ThorRenderSteps.nested', 'ThorSharedRender.probe',
    'ThorInput.applyEdits', 'ThorSharedRender.printed', 'ThorSharedOutput.inspect',
    'ThorSharedOutput.exact', 'ThorShipInput.snapshot', 'ThorShipStore.fetch',
    'ThorShipStore.fresh', 'ThorJoinDriver.drive', 'ThorIndexPublish.publish',
    'ThorScalarExecution.execution', 'ThorBoundary.Refines', 'ThorSharedPilot.edits',
}
SHORTCUTS = {'ThorScalarDelivery.build', 'ThorScalarDelivery.ordinary_build',
             'ThorScalarDriver.start', 'ThorScalarDriver.production'}


def check_shared(deps):
    used = {n for ns in deps.values() for n in ns}
    require(SHARED <= used, f'missing shared calculations {sorted(SHARED - used)}')
    require(not (SHORTCUTS & used or {'ThorScalarNative','ThorScalarRust','ThorJoinPilot'} & deps.keys()),
            'shared pilot depends on the closed translator')


# The token projection has its own totality result. Require its actual
# operations and prevent accidental use of a computed example as evidence.
FAMILY = {
    'ThorFamilyLex.scanned', 'ThorFrontLex.lex', 'ThorFrontLookup.search',
    'ThorFamilyPlan.planned', 'ThorFamilyPlan.enough', 'ThorFamilyDispatch.ordered',
    'ThorSemanticLayout.leaf', 'ThorRenderSteps.nested', 'ThorSharedRender.control',
    'ThorSharedRender.assemble', 'ThorInput.applyEdits', 'ThorFamilyApply.bodyEdits',
    'ThorFamilyApply.rendered', 'ThorSharedRender.printed', 'ThorSharedOutput.inspect',
    'ThorFamily.qualification', 'ThorShipInput.snapshot', 'ThorShipStore.fetch',
    'ThorShipStore.fresh', 'ThorJoinDriver.drive', 'ThorIndexPublish.publish',
    'ThorScalarExecution.execution', 'ThorBoundary.Refines',
}


def check_family(deps):
    used = {n for ns in deps.values() for n in ns}
    require(FAMILY <= used, f'missing scalar calculations {sorted(FAMILY - used)}')
    banned = SHORTCUTS | {'ThorSharedPilot.exampleFile', 'ThorSharedPilot.edits',
                          'ThorSharedRoute.matchesFile', 'ThorFamily.agrees', 'ThorFamily.replay'}
    require(not (banned & used or {'ThorScalarNative','ThorScalarRust','ThorJoinPilot'} & deps.keys()),
            'scalar family depends on a shortcut or on successful replay')


PACKET = FAMILY | {
    'ThorFamilyPacket.tree', 'ThorFamilyPacket.aligned', 'ThorFamilyPacket.dispatched',
    'ThorFamilyPacket.agreement', 'ThorSharedPilot.translate', 'ThorSharedRender.render',
    'ThorSharedRender.probe', 'ThorSemanticBoundary.derive', 'ThorSemanticProgram.scan',
    'ThorSemanticArithmetic.plan', 'ThorJoinShared.withFile',
}


def check_packet(deps):
    used = {n for ns in deps.values() for n in ns}
    require(PACKET <= used, f'missing full packet operations {sorted(PACKET - used)}')
    require(not ((SHORTCUTS | {'ThorSharedPilot.edits', 'ThorSharedPilot.exampleFile',
                               'ThorFamily.replay', 'ThorSharedPilot.replay'}) & used or
                 {'ThorScalarNative','ThorScalarRust','ThorJoinPilot'} & deps.keys()),
            'packet proof depends on a shortcut or on successful replay')


# The syntax theorem is independent of the scalar token reader and of
# all semantic or output checks. The composition theorem uses both routes.
SYNTAX = {
    'ThorFamilyLex.scanned', 'ThorFamilyWords.ident', 'ThorFamilyWords.decimal',
    'ThorFamilyTokens.normalized', 'ThorFamilyBody.infixRead', 'ThorFamilyBody.list',
    'ThorFamilyParse.sequence', 'ThorFamilyParse.parsed', 'ThorFamilySyntax.exactTree',
    'ThorFamilyMarks.exactMarks', 'ThorFamilyRows.layout', 'ThorFamilyWire.parsed',
    'ThorFrontParse.derive', 'ThorFrontParse.exportTree', 'ThorFrontParse.emit',
    'ThorFrontParse.marks', 'ThorFrontParse.topLevel', 'ThorFrontParse.block',
}

READER = SYNTAX | {
    'ThorFamilyGaps.exactGaps', 'ThorFamilyDetails.readAll', 'ThorFamilyDetails.parsed',
    'ThorFrontGrammar.details', 'ThorSemanticScope.readFile', 'ThorFrontResolve.valid',
    'ThorFamilyValid.valid', 'ThorFamilyReader.opened', 'ThorSemanticSites.openFile',
}

FRONTEND = READER | {
    'ThorFamilyCatalog.inspected', 'ThorFamilyDeclarations.read',
    'ThorFamilyReader.project', 'ThorFamilyFrontend.compute', 'ThorFamilyFrontend.checks',
    'ThorFamilyFrontend.equivalent', 'ThorFamilyFrontend.obligations',
    'ThorFamilyPacket.tree', 'ThorSemanticBoundary.derive', 'ThorFrontClosure.compute',
}

BINDINGS = READER | {
    'ThorFamilyBindings.registered', 'ThorFamilySignature.roleLinks', 'ThorFamilyLookup.visible',
    'ThorFamilyUnique.names', 'ThorFrontResolve.bindings', 'ThorFrontRoles.first',
    'ThorFrontLookup.search', 'ThorFrontResolve.observe',
}

SELECTION = BINDINGS | {
    'ThorFamilySelection.selected', 'ThorFamilyUses.rhs', 'ThorFamilyUses.result',
    'ThorFamilyChain.recover', 'ThorSemanticArithmetic.chain', 'ThorSemanticArithmetic.plan',
}

ANSWERS = BINDINGS | {
    'ThorFamilyAnswers.read', 'ThorFamilyTargets.complete', 'ThorFamilyTargets.spelling', 'ThorFamilyAttribute.lexical',
    'ThorFamilyProject.found', 'ThorFamilyProject.absent', 'ThorFamilyDeclarations.read',
    'ThorFrontProject.resolve', 'ThorFrontProject.collect', 'ThorFrontProject.enabled',
}

TRACE = (BINDINGS - READER) | {
    'ThorFamilyTargets.complete', 'ThorFamilyTargets.spelling', 'ThorFamilyProject.found',
    'ThorFamilyProject.absent', 'ThorFamilySchedule.exactTrace', 'ThorFrontProject.resolve',
    'ThorFrontProject.sites', 'ThorFrontProject.order', 'ThorFrontProject.replay',
}

REPORTS = TRACE | {
    'ThorFrontUnified.verify', 'ThorFrontUnified.components', 'ThorFrontClosure.fromReport',
    'ThorFamilyDeclarations.read', 'ThorFrontProject.collect',
}

RESOLUTION = FRONTEND | SELECTION | {
    'ThorFamilyShadow.names', 'ThorFamilySites.aligned', 'ThorFamilyResolution.equivalent',
    'ThorFamilyResolution.aligned', 'ThorFamilyResolution.obligations',
}


# A computed graph, a sufficient native-style report and the consequence
# of accepting an arbitrary report have different premise boundaries.
WALK = {
    'ThorFamilyOperands.readName', 'ThorFamilyArithmetic.rhs', 'ThorFamilyLocalTrace.last',
    'ThorFamilyLocalTrace.localRow', 'ThorFamilyTraversal.block', 'ThorFamilyTraversal.run',
    'ThorFamilyReach.scalar', 'ThorFamilyReach.empty', 'ThorFamilyReach.minimal',
    'ThorFrontBodies.analyze', 'ThorFrontBodies.walk', 'ThorFrontExpr.primary',
    'ThorFrontBodies.statement', 'ThorFrontScope.resolve', 'ThorFrontBodies.readBody',
}

ASSEMBLY = WALK | {
    'ThorFamilyDeclarations.read', 'ThorFamilyFormals.read', 'ThorFamilyWorld.built',
    'ThorFrontCatalog.assemble', 'ThorFrontCatalog.procedure', 'ThorFrontCatalog.formals',
    'ThorFrontCatalog.outputs', 'ThorFrontCatalog.parseType',
}

GRAPH = ASSEMBLY | {
    'ThorFrontClosure.compute', 'ThorFamilyFrontend.compute', 'ThorFamilyReach.budget',
    'ThorFamilyGraph.constructed',
}

TYPED_GRAPH = GRAPH | {
    'ThorFamilyGraph.summaries', 'ThorFamilyGraph.infer', 'ThorFamilyGraph.integer',
    'ThorFamilyGraph.table', 'ThorFamilyGraph.types', 'ThorSemanticBoundary.details',
    'ThorSemanticLayout.layout', 'ThorFrontFlow.summary', 'ThorFrontCanonical.coherent',
}

RESIDUAL = TYPED_GRAPH | RESOLUTION | {
    'ThorFamilyGraph.layout', 'ThorFamilyGraph.obligations', 'ThorFamilyGraph.equivalent',
}

WITNESS = ASSEMBLY | {
    'ThorFrontCompose.check', 'ThorFrontCompose.compareRows', 'ThorFamilyReport.expected',
    'ThorFamilyReport.ordered', 'ThorFamilyReport.unique', 'ThorFamilyReport.agreement',
}


ACCEPTED_GRAPH = GRAPH | {
    'ThorFamilyGraph.discovered', 'ThorFrontClosure.fromReport',
    'ThorFrontClosure.stable', 'ThorFrontCompose.check',
}


# The two link calculations must work before any graph report is checked.
# Only the proof of verifier acceptance needs a successful run, constructed
# from the image rather than supplied as a premise.
BODY = {
    'ThorFamilyAncestry.scan', 'ThorFamilyBodyFilter.isolated', 'ThorFamilyProcedures.owners',
    'ThorFamilyProcedures.fetched', 'ThorFrontProject.bodyLinks', 'ThorFrontProject.reference',
    'ThorFrontResolve.edge', 'ThorIndexFrontend.descends',
}

ENTRY_LINKS = BODY | {
    'ThorFamilyProcedures.uniqueMain', 'ThorFamilyProcedures.mainEdges',
    'ThorFamilyProcedures.plainMain', 'ThorFamilyBodyFilter.skip',
}

LINKS = BODY | TRACE | {
    'ThorFamilyProcedures.unique', 'ThorFamilyProcedures.edges', 'ThorFamilyProcedures.plain',
    'ThorFamilyProcedures.away', 'ThorFamilyLinks.names', 'ThorFamilyLinks.suffix',
    'ThorFamilyReferences.answer', 'ThorFamilyReferences.read', 'ThorFamilyReferences.inside',
    'ThorFrontProject.address', 'ThorFrontProject.answered', 'ThorFrontProject.traced',
    'ThorFrontProject.siteOfRow', 'ThorFamilyTraversal.refs', 'ThorFrontRoles.complete',
}

AGREEMENT = LINKS | ENTRY_LINKS | {
    'ThorFamilyLinks.scalar', 'ThorFamilyLinks.empty', 'ThorFamilyReport.agreement',
    'ThorFamilyReport.ordered', 'ThorFamilyReport.unique', 'ThorFamilyReport.compare',
    'ThorFamilyCoherence.rows', 'ThorFamilyCoherence.exactRun', 'ThorFamilyCoherence.run',
    'ThorFrontCanonical.generated', 'ThorFrontCanonical.canonical', 'ThorFrontCanonical.coherent',
    'ThorFrontUnified.matchesRow', 'ThorFrontCompose.compareRows',
}

UNIFIED = AGREEMENT | GRAPH | {
    'ThorFamilyCoherence.holds', 'ThorFamilyGraph.discovered', 'ThorFrontCanonical.recreate',
    'ThorFrontUnified.verify', 'ThorFrontProject.collect', 'ThorSemanticScope.indexed',
}

UNIQUE_RUN = UNIFIED | {
    'ThorFamilyCoherence.verified', 'ThorFrontUnified.deterministic', 'ThorFrontCanonical.fixed',
}

COHERENT_GRAPH = AGREEMENT | TYPED_GRAPH | {'ThorFamilyCoherence.holds', 'ThorFamilyGraph.derive'}

REVIEW_ONLY = AGREEMENT | RESIDUAL | {
    'ThorFamilyCoherence.holds', 'ThorFamilyCoherence.equivalent',
    'ThorFamilyCoherence.obligations', 'ThorFamilyFrontend.checked',
}


REQUESTS = {
    'ThorFamilyReviewRoles.resolved', 'ThorFamilyReviewRoles.sorted', 'ThorFamilyReviewRoles.insert',
    'ThorFamilyReviewSites.unmarked', 'ThorFamilyReviewSites.noField', 'ThorFamilyReviewSites.allRows',
    'ThorFamilyProcedures.owners', 'ThorFamilyRequests.mainKeyword', 'ThorFamilyRequests.select',
    'ThorFamilyRequests.restrict', 'ThorFamilySelection.keyword', 'ThorSemanticProgram.required',
    'ThorSemanticProgram.marked', 'ThorSemanticProgram.requests',
}

CHAIN = {
    'ThorSemanticArithmetic.binding', 'ThorSemanticArithmetic.chain', 'ThorSemanticArithmetic.plan',
    'ThorSemanticSites.children', 'ThorSemanticSites.locked', 'ThorFamilyReviewChain.row',
    'ThorFamilyReviewChain.order', 'ThorFamilyReviewChain.plain', 'ThorFamilyReviewChain.coverage',
}

IMMUTABLE = CHAIN | {
    'ThorFamilyReviewBody.accounted', 'ThorFamilySelection.selected', 'ThorFamilySelection.sequence',
}

EFFECTS = {
    'ThorFamilySelection.selected', 'ThorFamilyUnique.intTypes', 'ThorSemanticArithmetic.plan',
    'ThorFamilyReviewBody.code', 'ThorSemanticEffects.bodyCode', 'ThorSemanticEffects.project',
    'ThorSemanticEffects.paths', 'ThorFamilySignature.roleLinks',
}

CLOSED_EXIT = EFFECTS | {
    'ThorFamilyReviewBody.projected', 'ThorFamilyReviewBody.clean', 'ThorSemanticEffects.allExits',
    'ThorPermitFlow.Closed', 'ThorPermitFlow.run', 'ThorPermitFlow.schedule', 'ThorPermitOwners.Good',
}

MANDATORY = REQUESTS | EFFECTS | READER | {
    'ThorFamilyRequests.exactList', 'ThorFamilyReviewSites.permission', 'ThorFamilyReviewSites.destinations',
    'ThorFamilyReviewSites.noAssignments', 'ThorSemanticSites.directError', 'ThorSemanticSites.directWrites',
    'ThorSemanticProgram.complete', 'ThorSemanticProgram.selected', 'ThorSemanticProgram.scan',
    'ThorFamilyFrontend.checks', 'ThorFamilyReview.each', 'ThorFamilyReview.success',
    'ThorFamilyReviewBody.accepted', 'ThorFamilyReviewBody.projected', 'ThorFamilyReviewBody.clean',
    'ThorSemanticEffects.decidePaths',
}

CHECKED_TREE = REVIEW_ONLY | MANDATORY
FULL = CHECKED_TREE | {'ThorFamilyFull.tree', 'ThorFamilyPacket.agreement', 'ThorFamily.bridge'}


BOTH_BUILDS = FULL | {
    'ThorFamilyFull.matchesPlan', 'ThorSharedRoute.available', 'ThorSharedRoute.availableWith',
    'ThorFamily.edits', 'ThorSharedRoute.build', 'ThorSharedRoute.buildWith', 'ThorIndexPublish.publish',
}


# The model still runs the full general reader. The second, independent
# recognizer is used only to check the native candidate at handoff.
HANDOFF = BOTH_BUILDS | {
    'ThorFamilyFull.sameBuild', 'ThorHandoffProgram.recognized', 'ThorHandoffProgram.rendered',
    'ThorHandoffProgram.expected', 'ThorScalarNative.complete', 'ThorScalarNative.checked',
    'ThorScalarRust.printed', 'ThorHandoffAgreement.correspondence', 'ThorHandoffAgreement.active',
    'ThorHandoffNative.selected', 'ThorHandoffNative.checked', 'ThorHandoffNative.submit',
    'ThorHandoffNative.check', 'ThorSharedRoute.consumeDir', 'ThorIndexPublish.exact_files',
}
NATIVE = HANDOFF | {'ThorHandoffNative.first','ThorHandoffAgreement.enforced'}
UNIQUE = NATIVE | {'ThorHandoffNative.production', 'ThorHandoffPrefix.fresh',
                   'ThorHandoffPrefix.terminates','ThorSharedOutput.preserves'}
FILE_CHECK = NATIVE | {'ThorHandoffNative.production','ThorHandoffNative.commandOK',
                       'ThorHandoffFiles.inputs_iff','ThorHandoffFiles.inventory_iff',
                       'ThorHandoffFiles.inputs','ThorHandoffFiles.inventory','ThorHandoffFiles.launch'}
SOURCES = {'ThorScalarRust.installed','ThorHandoffInstalled.emitter','ThorHandoffInstalled.linked',
           'ThorHandoffRust.source','ThorHandoffProgram.before','ThorHandoffProgram.after',
           'ThorHandoffRust.emit','ThorStructured.validatorParts','ThorHandoffInstalled.adapter'}


def check_native(deps, required):
    used = {n for ns in deps.values() for n in ns}
    require(required <= used, f'missing native operations {sorted(required-used)}')
    banned = SHORTCUTS | {'ThorSharedPilot.exampleFile', 'ThorSharedPilot.edits',
                          'ThorFamily.replay','ThorSharedPilot.replay','ThorScalarRust.execute'}
    require(not (banned & used), 'native proof depends on a shortcut')


def check_replay(deps, theorem):
    used = {n for ns in deps.values() for n in ns}
    required = FULL | {'ThorFamilyPacket.replay_factor', 'ThorSharedPilot.replay', 'ThorFamily.replay'}
    if theorem == 'ThorFamilyFull.replay_iff':
        required |= {'ThorFamilyPacket.replay_iff', 'ThorSharedRoute.consumeDir', 'ThorSharedRoute.build'}
    else:
        required |= {'ThorFamilyFull.matchesPlan', 'ThorScalar.exact_read'}
    require(required <= used, f'missing replay operations {sorted(required - used)}')
    require(not ((SHORTCUTS | {'ThorSharedPilot.exampleFile', 'ThorSharedPilot.edits'}) & used),
            'replay proof depends on a shortcut')


def check_frontend(deps, required):
    used = {n for ns in deps.values() for n in ns}
    require(required <= used, f'missing frontend operations {sorted(required - used)}')
    banned = SHORTCUTS | {'ThorSharedPilot.exampleFile', 'ThorSharedPilot.edits',
                          'ThorFamily.replay', 'ThorSharedPilot.replay'}
    if required in (REQUESTS, CHAIN, IMMUTABLE, EFFECTS, CLOSED_EXIT, MANDATORY,
                    SYNTAX, READER, SELECTION, ANSWERS, TRACE, REPORTS,
                    WALK, GRAPH, WITNESS, TYPED_GRAPH, ACCEPTED_GRAPH,
                    LINKS, ENTRY_LINKS, AGREEMENT, UNIFIED, UNIQUE_RUN, COHERENT_GRAPH):
        banned |= {'ThorFamilyPlan.readPlan', 'ThorFamilyFrontend.obligations',
                   'ThorFamilyResolution.obligations', 'ThorFamilyPacket.aligned',
                   'ThorFamilyPacket.tree', 'ThorScalar.read', 'ThorSharedRender.render'}
    if required in (WALK, GRAPH, WITNESS, TYPED_GRAPH, ACCEPTED_GRAPH,
                    LINKS, ENTRY_LINKS, AGREEMENT, UNIFIED, UNIQUE_RUN, COHERENT_GRAPH):
        banned |= {'ThorFamilyGraph.obligations', 'ThorFamilyGraph.correct',
                   'ThorFamilyFrontend.checked'}
    if required in (WALK, GRAPH, TYPED_GRAPH, LINKS, ENTRY_LINKS):
        banned |= {'ThorFamilyReport.expected', 'ThorFrontCompose.check',
                   'ThorFrontUnified.verify', 'ThorFrontClosure.fromReport'}
    if required in (AGREEMENT, COHERENT_GRAPH, REVIEW_ONLY, CHECKED_TREE, FULL, BOTH_BUILDS):
        banned |= {'ThorFrontCompose.check', 'ThorFrontUnified.verify',
                   'ThorFamilyGraph.accepted', 'ThorFrontClosure.fromReport'}
    if required == WITNESS:
        banned |= {'ThorFamilyGraph.accepted', 'ThorFrontClosure.fromReport'}
    require(not (banned & used), 'frontend proof depends on a shortcut or successful replay')


GRAMMAR = {
    'ThorGrammarClosure.files': {
        'ThorGrammarClosure.wholeFile', 'ThorGrammarProject.dialect', 'ThorFrontParse.thorMode'},
    'ThorGrammarClosure.bytes': {
        'ThorSyntaxInput.characterization', 'ThorSyntaxInput.anyHistory',
        'ThorFrontGrammar.selectionExact', 'ThorFrontGrammar.positionsExact',
        'ThorGrammarClosure.classifyRows', 'ThorGrammarClosure.catalog'},
    'ThorGrammarClosure.packet': {
        'ThorGrammarClosure.complete','ThorFrontResolve.classified','ThorGrammarProject.recognized'},
    'ThorGrammarClosure.wholeFile': {
        'ThorGrammarClosure.complete', 'ThorGrammarClosure.requiredRules',
        'ThorGrammarCoverage.total', 'ThorGrammarCoverage.routes', 'ThorGrammarCoverage.everyMember',
        'ThorGrammarProject.project', 'ThorProjectConfig.selection', 'ThorProjectChoice.branches',
        'ThorProjectChoice.reservations', 'ThorGrammarTables.links', 'ThorGrammarTables.judgments'},
    'ThorGrammarCoverage.routes': {
        'ThorGrammarCoverage.finite', 'ThorGrammarCoverage.caseRules', 'ThorGrammarCoverage.classify'},
    'ThorGrammarProject.choices': {'ThorGrammarProject.axes','ThorGrammarCoverage.exactContexts'},
    'ThorGrammarSource.reader': {'ThorSyntaxInput.fromGrammar', 'ThorGrammarSource.observe',
        'ThorSyntaxInput.anyHistory', 'ThorFrontGrammar.selectionFromGrammar',
        'ThorFrontGrammar.positionsExact','ThorGrammarSource.editSymbol','ThorGrammarSource.feature'},
}


# Fail if the combined statements stop using the independent implementations.
# These dependencies track the resolved model only. They do not discharge
# the correspondence requirements for native discovery or serialization.
COMPOSITION = {
    'ThorC1ScanBoundary.fromRequest': {'ThorC15Driver.fromRequest', 'ThorC1ScanBoundary.file',
        'ThorC1ScanBoundary.requiresMode', 'ThorFrontDiscovery.files',
        'ThorC1ScanBoundary.scannerLaws', 'ThorC1ScanBoundary.Physical.agreement'},
    'ThorC1ScanBoundary.Physical.agreement': {'ThorC1ScanBoundary.Physical.parsing',
        'ThorC1ScanBoundary.Physical.discovery', 'ThorC1ScanBoundary.Physical.details',
        'ThorC1ScanBoundary.Physical.origin', 'ThorC1ScanBoundary.Physical.resumed'},
    'ThorC1ScanBoundary.scannerLaws': {'ThorC1ScanBoundary.Surface.increment',
        'ThorC1ScanBoundary.Surface.rejects', 'ThorC1ScanBoundary.Surface.adjacent',
        'ThorC1ScanBoundary.Surface.diagnostics', 'ThorC1ScanBoundary.Prologue.original',
        'ThorC1ScanBoundary.Prologue.requiresEvents'},
    'ThorC1ScanBoundary.Prologue.requiresEvents': {'ThorC1ScanBoundary.Prologue.decoded'},
    'ThorC1ScanBoundary.Surface.increment': {'ThorC1ScanBoundary.decoded', 'ThorC15Scan.step',
        'ThorC1Leading.decoded'},
    'ThorC1ScanBoundary.file': {'ThorC1Leading.scanned', 'ThorC1Position.position',
        'ThorC1Leading.initialized', 'ThorC1Files.scanner', 'ThorC1Files.splitReader'},
    'ThorC1ScanBoundary.requiresMode': {'ThorC1ScanBoundary.decoded', 'ThorC15Scan.step',
        'ThorC1Leading.decoded'},
    'ThorC15Driver.fromRequest': {'ThorC1Driver.fromRequest', 'ThorC15Driver.linked',
        'ThorC15Driver.decisions', 'ThorC1Driver.launch'},
    'ThorC15Driver.linked': {'ThorC15Driver.indexed', 'ThorC15Bind.resolved',
        'ThorC15Index.iterate', 'ThorC15Scope.overlays', 'ThorC15Lookup.lookupExact'},
    'ThorC15Driver.decisions': {'ThorC15Digits.correspondence', 'ThorC15Cursor.correspondence',
        'ThorC15Driver.normalOperator',
        'ThorC15Scan.trace', 'ThorC15Parse.execute', 'ThorC15Bind.installed'},
    'ThorC1Driver.fromRequest': {'ThorShipInput.snapshot', 'ThorC1Input.load', 'ThorC1Input.effective',
        'ThorC1Driver.composition', 'ThorC1Input.flags', 'ThorShipInput.listing', 'ThorC1Input.physical'},
    'ThorC1Driver.composition': {'ThorC1Driver.observed', 'ThorC1Bindings.checked', 'ThorParsedTotal.composition',
        'ThorC1Bindings.extracted', 'ThorParsedBehavior.project'},
    'ThorC1Driver.observed': {'ThorC1Driver.delivered', 'ThorC1Bindings.report', 'ThorC1Driver.matchesBoth'},
    'ThorC1Driver.delivered': {'ThorParsedTotal.composition', 'ThorC1Bindings.source', 'ThorC1Bindings.queries',
        'ThorC1Bindings.graph', 'ThorParsedLift.keeps'},
    'ThorC1Bindings.checked': {'ThorC1Files.correspondence', 'ThorFrontOrigin.resolvedSlot',
        'ThorFrontGraph.origin', 'ThorC1Bindings.queries', 'ThorC1Bindings.source'},
    'ThorParsedDelivery.independent': {'ThorParsedLink.replay'},
    'ThorParsedDelivery.installed': {'ThorParsedDelivery.active', 'ThorParsedDelivery.ready', 'ThorParsedPublication.required',
        'ThorParsedReadback.aligned'},
    'ThorParsedBehavior.project': {'ThorParsedBehavior.histories', 'ThorParsedDelivery.installed', 'ThorParsedInvocation.allDepths',
        'ThorParsedReadback.execution'},
    'ThorParsedFast.decision': {'ThorParsedFast.exact', 'ThorParsedFast.fallback', 'ThorScalarDriver.production',
        'ThorScalarNative.recognized', 'ThorScalarRust.compiled'},
    'ThorParsedTotal.selected': {'ThorParsedGraph.exact', 'ThorParsedGraph.body', 'ThorParsedTargets.derived',
        'ThorParsedTypes.results', 'ThorParsedTypes.defaults', 'ThorParsedTypes.choice'},
    'ThorParsedTotal.staged': {'ThorParsedDemand.ordered', 'ThorParsedLink.complete', 'ThorParsedLink.specialization'},
    'ThorParsedTotal.reviewed': {'ThorParsedReview.agreement', 'ThorParsedClosed.reaches',
        'ThorParsedPermission.everyWrite', 'ThorParsedPermission.alias', 'ThorParsedMandatory.references',
        'ThorParsedMandatory.allExits', 'ThorParsedMandatory.contracts'},
    'ThorParsedTotal.decision': {'ThorParsedTotal.selected', 'ThorParsedTotal.staged', 'ThorParsedTotal.reviewed',
        'ThorParsedBehavior.project', 'ThorParsedDelivery.independent', 'ThorParsedDelivery.rejected',
        'ThorParsedLink.checked', 'ThorParsedTotal.accounting', 'ThorParsedTotal.reason'},
    'ThorParsedTotal.Payload.decision': {'ThorParsedHelpers.owned', 'ThorParsedPayload.value',
        'ThorParsedLibrary.ordered'},
    # Require the actual input and execution paths as well as the
    # connecting theorems. A proof about two supplied programs would
    # otherwise lose the earlier B stages without changing its binders.
    'ThorParsedTotal.composition': {
        'ThorOccurrenceProject.project', 'ThorParsedProgram.atSite', 'ThorParsedTargets.derive',
        'ThorParsedReview.checks', 'ThorParsedDemand.build', 'ThorParsedFrame.frame',
        'ThorParsedRegion.assemble', 'ThorParsedLink.checked', 'ThorParsedHelpers.owned',
        'ThorParsedPublication.required', 'ThorParsedReadback.fresh', 'ThorParsedBehavior.project',
        'ThorParsedTotal.decision', 'ThorParsedFast.decision', 'ThorParsedTotal.Payload.decision',
        'ThorParsedBlueprint.expand', 'ThorParsedRecipe.assembly', 'ThorParsedReadback.execution',
        'ThorParsedHost.replay', 'ThorInvokeHistory.histories', 'ThorScalarDriver.production'},
    'ThorParsedBlueprint.retains': {'ThorParsedBlueprint.depth', 'ThorParsedBlueprint.literal'},
    'ThorParsedRecipe.assembly': {'ThorParsedRecipe.each', 'ThorParsedRecipe.every'},
    'ThorParsedReadback.fresh': {'ThorParsedRecipe.assembly'},
    'ThorParsedReadback.execution': {'ThorHelperProgram.supported', 'ThorInvokeHistory.histories', 'ThorParsedReadback.aligned',
        'ThorParsedReadback.fresh'},
    'ThorParsedPayload.value': {'ThorParsedLibrary.same', 'ThorParsedPayload.contexts', 'ThorParsedPayload.recovered'},
    'ThorParsedSpans.span': {'ThorParsedSpans.emitted', 'ThorParsedSpans.retained'},
    'ThorParsedPublication.required': {'ThorParsedLink.rows', 'ThorParsedPublication.accounts', 'ThorParsedPublication.positions'},
    'ThorParsedPublication.reproducible': {'ThorParsedLink.replay'},
    'ThorParsedLibrary.same': {'ThorHelperCode.emitted'},
    'ThorParsedLibrary.publication': {'ThorHelperEffects.usable'},
    'ThorParsedLibrary.ordered': {'ThorHelperWorkers.execution'},
    'ThorParsedHelpers.generated': {'ThorParsedLibrary.same'},
    'ThorParsedHelpers.owned': {'ThorParsedAllocation.backing', 'ThorParsedHelpers.generated', 'ThorParsedLibrary.publication'},
    'ThorParsedCalls.executable': {'ThorInvokePlan.parameters'},
    'ThorParsedCalls.origin': {'ThorInvokePlan.dynamicTarget'},
    'ThorParsedClosed.reaches': {'ThorFrontFlow.covered'},
    'ThorParsedLink.replay': {'ThorParsedHost.replay'},
    'ThorParsedLink.checked': {'ThorParsedLift.keeps', 'ThorParsedReview.complete'},
    'ThorParsedInvocation.linked': {'ThorParsedLink.checked', 'ThorParsedLink.rows'},
    'ThorParsedInvocation.agreement': {'ThorHelperProgram.supported', 'ThorInvokeHistory.histories', 'ThorParsedInvocation.replay'},
    'ThorParsedInvocation.allDepths': {'ThorInvokeHistory.complete', 'ThorInvokeHistory.diagonal', 'ThorParsedInvocation.agreement'},
    'ThorParsedDispatch.destination': {'ThorParsedCalls.executable'},
    'ThorParsedDispatch.callback': {'ThorInvokePlan.dynamicTarget', 'ThorInvokePlan.nilHandle', 'ThorParsedCalls.executable'},
    'ThorParsedDispatch.nilTrap': {'ThorInvokePlan.nilHandle'},
    'ThorParsedWrite.localScope': {'ThorLocalTyping.layoutExact', 'ThorParsedWrite.installed'},
    'ThorParsedRegion.pending': {'ThorParsedRegion.assembled', 'ThorParsedRegion.linked', 'ThorRegionCode.scheduled'},
    'ThorParsedRegion.nested': {'ThorParsedRegion.assembled', 'ThorParsedRegion.linked', 'ThorRegionProof.allDepths',
        'ThorRegionProof.complete'},
    'ThorParsedFrame.field': {'ThorElabLayout.declared', 'ThorSemanticLayout.offsets', 'ThorSemanticLayout.same'},
    'ThorParsedFrame.input': {'ThorParsedFrame.field', 'ThorParsedTargets.derived', 'ThorParsedTrace.trace'},
    'ThorParsedFrame.project': {'ThorParsedFrame.placed', 'ThorParsedFrame.stable'},
    'ThorParsedHeap.cell': {'ThorParsedHeap.writes', 'ThorPlaceMemory.atCell'},
    'ThorParsedHeap.replaced': {'ThorPermitOwners.relocation'},
    'ThorParsedAllocation.entered': {'ThorParsedAllocation.fresh'},
    'ThorParsedStorage.same': {'ThorParsedFrame.project', 'ThorParsedHost.program'},
    'ThorParsedStorage.constructor': {'ThorParsedAllocation.backing', 'ThorParsedAllocation.fresh', 'ThorParsedMaterial.available'},
    'ThorParsedStorage.exit': {'ThorParsedHeap.sequence', 'ThorPermitOwners.erased', 'ThorPermitOwners.preservation',
        'ThorPermitOwners.promotion', 'ThorPermitOwners.untagged'},
    'ThorParsedStorage.destroyed': {'ThorPermitOwners.expired'},
    'ThorParsedPure.returned': {'ThorParsedPure.onlyInputs'},
    'ThorParsedConstant.closed': {'ThorParsedConstant.translated'},
    'ThorParsedJobs.dependencies': {'ThorParsedJobs.identity', 'ThorStageCache.dependencies'},
    'ThorParsedJobs.distinct': {'ThorParsedJobs.identity'},
    'ThorParsedDemand.ordered': {'ThorParsedDemand.lexical', 'ThorStagePlan.once'},
    'ThorParsedHost.program': {'ThorParsedHost.invariant', 'ThorParsedHost.replay', 'ThorParsedJobs.equivalent',
        'ThorStageSchedule.replay'},
    'ThorParsedHost.stop': {'ThorParsedJobs.interrupted', 'ThorStageExecute.noRetry'},
    'ThorParsedMaterial.available': {'ThorParsedHost.delivery', 'ThorParsedJobs.computed', 'ThorParsedMandatory.admitted',
        'ThorParsedMaterial.prepared', 'ThorStageMaterial.independent', 'ThorStageMaterial.materialized',
        'ThorStageMaterial.survives'},
    'ThorParsedChecks.imported': {'ThorParsedChecks.localTable'},
    'ThorParsedSurface.provenance': {'ThorFrontPackage.image'},
    'ThorParsedReview.mandatory': {'ThorParsedReview.noErrors'},
    'ThorParsedMandatory.admitted': {'ThorParsedGraph.inputs', 'ThorParsedReview.agreement', 'ThorParsedReview.complete',
        'ThorParsedSurface.unchanged'},
    'ThorParsedMandatory.allExits': {'ThorParsedExits.exact', 'ThorParsedExits.exhaustive', 'ThorParsedReview.every',
        'ThorSemanticEffects.legal'},
    'ThorParsedMandatory.contracts': {'ThorParsedReview.every', 'ThorSemanticContract.precise', 'ThorSemanticProgram.implemented'},
    'ThorParsedMandatory.references': {'ThorParsedReview.every'},
    'ThorParsedMandatory.reachable': {'ThorFrontFlow.covered', 'ThorFrontFlow.member'},
    'ThorParsedTransfer.continuations': {'ThorParsedTransfer.resumes', 'ThorSemanticEffects.legal'},
    'ThorParsedFit.call': {
        'ThorParsedTypes.choice','ThorParsedGraph.body','ThorParsedGraph.exact',
        'ThorParsedProgram.procedure','ThorParsedOverloads.selected','ThorParsedOverloads.conversions',
        'ThorParsedTypes.distinct','ThorSemanticCalls.calls','ThorFrontFiles.visible'},
    'ThorParsedFit.indirect': {
        'ThorParsedTargets.derived','ThorSemanticCalls.source','ThorParsedGraph.inputs'},
    'ThorParsedFit.replay': {
        'ThorParsedTrace.consistent','ThorFrontCanonical.deterministic','ThorParsedIndex.projects'},
    'ThorParsedTrace.reference': {
        'ThorParsedResolve.addressed','ThorParsedResolve.ordered','ThorParsedBindings.registered',
        'ThorParsedBindings.promoted','ThorSemanticCalls.source','ThorFrontOrigin.typedOrigin'},
    'ThorParsedTypes.results': {'ThorFrontBodies.checkedResults','ThorFrontResults.slot'},
    'ThorParsedTypes.defaults': {'ThorFrontBodies.checkedDefaults','ThorFrontBodies.evaluatedDefault'},
    'ThorParsedOverloads.tie': {'ThorParsedOverloads.one','ThorFrontDispatch.exactWinners'},
    'ThorParsedTargets.origin': {'ThorParsedTargets.enabled','ThorParsedIndex.shape','ThorFrontOrigin.resolvedSlot'},
    'ThorParsedProgram.expression': {
        'ThorOccurrenceReceipt.indexed','ThorParsedTree.parsed','ThorParsedTree.unique',
        'ThorParsedProgram.recovers','ThorParsedProgram.evaluates','ThorParsedPlan.recovered',
        'ThorParsedPlan.natural','ThorParsedEval.collect','ThorParsedEval.result'},
    'ThorParsedProgram.procedure': {
        'ThorParsedBodies.declaration','ThorParsedBodies.authentic','ThorParsedTree.parsed',
        'ThorParsedTree.unique','ThorParsedProgram.recovers'},
    'ThorParsedLocal.abrupt': {'ThorParsedLocal.scope','ThorLocalTyping.installExact'},
    'ThorOccurrenceReceipt.occurrence': {
        'ThorOccurrenceProject.parsed', 'ThorOccurrenceProject.enabled',
        'ThorOccurrenceChoice.exactly', 'ThorOccurrenceChoice.enabled', 'ThorOccurrenceScope.children',
        'ThorOccurrenceScope.containers', 'ThorOccurrenceScope.unique', 'ThorOccurrenceRoles.atSite',
        'ThorFrontRoles.complete', 'ThorFrontRoles.sound', 'ThorFrontResolve.ordered'},
    'ThorOccurrenceReceipt.indexed': {
        'ThorOccurrenceProject.parsed', 'ThorFrontGrammar.positionsExact',
        'ThorOccurrenceProject.positions', 'ThorOccurrenceRoles.faithful',
        'ThorOccurrenceRoles.samePositions', 'ThorFrontOverlay.stable'},
    'ThorOccurrenceReceipt.admitted': {
        'ThorOccurrenceProject.obligations','ThorCompositeSelection.reviewed','ThorGrammarClosure.complete'},
    'ThorOccurrenceProject.comment': {'ThorFrontGrammar.triviaExact'},
    'ThorCompositeDelivery.strict': {
        'ThorCompositeDelivery.admission', 'ThorCompositeDelivery.position',
        'ThorCompositeDelivery.disk', 'ThorCompositeDelivery.execution',
        'ThorPrintExecution.execution', 'ThorCompositeMachine.enclosed',
        'ThorCompositeMachine.nested', 'ThorInvokeHistory.outcome'},
    'ThorCompositeDelivery.admission': {
        'ThorCompositeDelivery.ordered_iff', 'ThorCompositeDelivery.compared'},
    'ThorCompositePublication.delivered': {
        'ThorCompositeEvidence.whole', 'ThorCompositePublication.checked', 'ThorCompositePublication.used',
        'ThorCompositePublication.replace', 'ThorCompositePublication.action'},
    'ThorCompositePublication.located': {
        'ThorPrintBoundary.projectRead', 'ThorPrintBoundary.file', 'ThorPrintBoundary.extracted',
        'ThorPrintBoundary.retained', 'ThorPrintNames.linked'},
    'ThorCompositeEvidence.whole': {
        'ThorCompositeBehavior.composition', 'ThorCompositeEvidence.exactRows', 'ThorCompositeEvidence.fresh',
        'ThorCompositeSelection.demanded', 'ThorCompositeBehavior.reuse', 'ThorCompositeAssembly.restored'},
    'ThorCompositeBehavior.composition': {
        'ThorCompositeBehavior.correct', 'ThorCompositeBehavior.behavior',
        'ThorCompositeSelection.covered', 'ThorGrammarClosure.complete', 'ThorGrammarProject.project',
        'ThorCompositeAssembly.arguments', 'ThorCompositeAssembly.link', 'ThorCompositeAssembly.restored',
        'ThorCompositeMachine.allLevels', 'ThorCompositeMachine.nested', 'ThorCompositeMachine.advance',
        'ThorCompositeStorage.image', 'ThorPermitStorage.sequence', 'ThorRegionCode.full',
        'ThorCompositeProject.same', 'ThorPermitGraph.decision', 'ThorProjectProgram.resolution',
        'ThorCompositeStage.prepared', 'ThorCompositeStage.sound', 'ThorProjectProgram.replay',
        'ThorHelperCode.emitted', 'ThorHelperWorkers.execution', 'ThorPrintSyntax.roundtrip',
        'ThorInvokeHistory.outcome', 'ThorInvokeHistory.unique', 'ThorInvokeHistory.diagonal'},
    'ThorCompositeBehavior.rejection': {
        'ThorCompositeBehavior.read_iff', 'ThorCompositeAssembly.assembly', 'ThorCompositeSelection.selected'},
    'ThorCompositeBehavior.reuse': {
        'ThorCompositeAssembly.assembly', 'ThorCompositeStage.invariant', 'ThorCompositeStage.delivered'},
    'ThorCompositeProject.installed': {'ThorCompositeProject.compiled', 'ThorPermitProgram.selected'},
    'ThorCompositeClients.declaration': {
        'ThorComposition.history', 'ThorInvokeLink.clientLink', 'ThorInvokeLink.implementation',
        'ThorExpressionLocal.accepted', 'ThorExpressions.ready', 'ThorTyped.Contexts.canonical',
        'ThorExpressionSlots.prepared', 'ThorRegionLocal.declaration', 'ThorInvokeLink.region',
        'ThorCompositeMachine.allLevels'},
    'ThorCompositePrint.bytes': {
        'ThorPrintExecution.execution', 'ThorPrintExecution.decoded', 'ThorCompositePrint.parsed'},
}


def review(row, name, groups, modules):
    args = row['binders']
    labels = partition(groups, [b['name'] for b in args], name)
    require(len(labels) == len(args), f'{name}: ambiguous binder')
    for arg in args:
        label = labels[arg['name']]
        require(arg['proposition'] == (label in PROPOSITIONS), f'{name}: changed premise {arg["name"]}')
    deps = row.get('dependencies', {})
    require(deps and deps.keys() <= modules and name in deps.get(row['module'], []),
            f'{name}: missing dependency root or unknown module')
    if name in {'ThorSharedPilot.ordinary', 'ThorSharedPilot.correct'}:
        check_shared(deps)
    if name == 'ThorFamily.correct':
        check_family(deps)
    if name == 'ThorFamilyWire.parsed':
        check_frontend(deps, SYNTAX)
    if name == 'ThorFamilyReader.total':
        check_frontend(deps, READER)
    if name in {'ThorFamilyFrontend.equivalent', 'ThorFamilyFrontend.correct'}:
        check_frontend(deps, FRONTEND)
    if name == 'ThorFamilySelection.opened':
        check_frontend(deps, SELECTION)
    if name == 'ThorFamilyAnswers.complete':
        check_frontend(deps, ANSWERS)
    if name == 'ThorFamilySchedule.exactTrace':
        check_frontend(deps, TRACE)
    if name == 'ThorFamilySchedule.both':
        check_frontend(deps, REPORTS)
    if name in {'ThorFamilyResolution.equivalent', 'ThorFamilyResolution.correct'}:
        check_frontend(deps, RESOLUTION)
    if name in {'ThorFamilyReach.budget', 'ThorFamilyReach.reachable'}:
        check_frontend(deps, WALK)
    if name == 'ThorFamilyGraph.discovered':
        check_frontend(deps, GRAPH)
    if name == 'ThorFamilyReport.witnessed':
        check_frontend(deps, WITNESS)
    if name == 'ThorFamilyGraph.accepted':
        check_frontend(deps, ACCEPTED_GRAPH)
    if name == 'ThorFamilyGraph.derive':
        check_frontend(deps, TYPED_GRAPH)
    if name in {'ThorFamilyGraph.equivalent', 'ThorFamilyGraph.correct'}:
        check_frontend(deps, RESIDUAL)
    if name == 'ThorFamilyLinks.scalar':
        check_frontend(deps, LINKS)
    if name == 'ThorFamilyLinks.empty':
        check_frontend(deps, ENTRY_LINKS)
    if name == 'ThorFamilyCoherence.holds':
        check_frontend(deps, AGREEMENT)
    if name == 'ThorFamilyCoherence.verified':
        check_frontend(deps, UNIFIED)
    if name == 'ThorFamilyCoherence.unique':
        check_frontend(deps, UNIQUE_RUN)
    if name == 'ThorFamilyCoherence.derive':
        check_frontend(deps, COHERENT_GRAPH)
    if name in {'ThorFamilyCoherence.equivalent', 'ThorFamilyCoherence.correct'}:
        check_frontend(deps, REVIEW_ONLY)
    checks = {
        'ThorFamilyReviewChain.rejectCall': CHAIN, 'ThorFamilyFull.sameBuild': BOTH_BUILDS,
        'ThorFamilyRequests.exactList': REQUESTS, 'ThorFamilyReviewBody.immutable': IMMUTABLE,
        'ThorFamilyReviewBody.projected': EFFECTS, 'ThorFamilyReviewBody.closed': CLOSED_EXIT,
        'ThorFamilyReview.fromBytes': MANDATORY, 'ThorFamilyFull.tree': CHECKED_TREE,
        'ThorFamilyFull.matchesPlan': FULL, 'ThorFamilyFull.transfer': FULL,
        'ThorFamilyFull.correct': CHECKED_TREE,
    }
    native = {
        'ThorHandoffFiles.directory': UNIQUE | {
            'ThorHandoffFiles.attempt_iff', 'ThorHandoffFiles.discovered', 'ThorHandoffFiles.scan',
            'ThorHandoffFiles.inputs_iff', 'ThorHandoffFiles.inventory_iff', 'ThorHandoffFiles.configured',
            'ThorHandoffFiles.attempt', 'ThorHandoffInstalled.unique', 'ThorHandoffNative.commandOK'},
        'ThorHandoffFiles.launch_iff': FILE_CHECK,
        'ThorHandoffNative.production': NATIVE, 'ThorHandoffNative.retries': HANDOFF,
        'ThorHandoffInstalled.unique': UNIQUE, 'ThorHandoffInstalled.installedPrograms': SOURCES,
    }
    if name in COMPOSITION:
        used = {n for ns in deps.values() for n in ns}
        missing = COMPOSITION[name] - used
        require(not missing, f'{name}: missing composition proof dependencies {sorted(missing)}')
    if name in GRAMMAR:
        used = {n for ns in deps.values() for n in ns}
        require(GRAMMAR[name] <= used, f'{name}: missing grammar proof dependencies {sorted(GRAMMAR[name]-used)}')
    if name in native:
        check_native(deps, native[name])
    if name in checks:
        check_frontend(deps, checks[name])
    if name in {'ThorFamilyFull.replay_iff', 'ThorFamilyFull.sameReplay'}:
        check_replay(deps, name)
    if name in {'ThorFamilyFull.correct', 'ThorFamilyPacket.correct', 'ThorFamilyFrontend.correct',
                'ThorFamilyCoherence.correct',
                'ThorFamilyResolution.correct', 'ThorFamilyGraph.correct'}:
        check_packet(deps)
    return dict(arguments=labels, modules=sorted(deps), declarations=sum(map(len,deps.values())))


def audit(rows, data, coverage):
    facts = data['facts']
    duties = partition(DUTIES, facts, 'whole-language requirements')
    kinds = boundary.load(boundary.LEDGER)['assumptions']
    for fact, duty in duties.items():
        kind = kinds[fact.split('.')[0]]['kind']
        require((duty in ('external','evidence')) == (kind in ('external','evidence')) and
                (duty == 'external') == (kind == 'external'), f'{fact}: incorrect trust boundary')
    modules = {m for entry in data['interfaces'].values() for m in entry['modules']}
    roots = {name:review(rows['theorem'][name],name,groups,modules) for name,groups in ROOTS.items()}
    opened = {}
    for row in data['routes']:
        for key in row['rules']:
            for goal, inputs in row.items():
                if goal == 'rules':
                    continue
                tag = key+'/'+goal
                require(tag not in opened and inputs and set(inputs) <= duties.keys(), f'invalid route {tag}')
                opened[tag] = inputs
    missing = {key+'/'+goal for key,rule in coverage['rules'].items()
               for goal,entry in rule['obligations'].items() if not entry['model']}
    require(opened.keys() == missing, 'open obligation routes changed')
    return dict(roots=roots, requirements=duties, open=opened,
                universal=dict(theorem=None, contract='ThorBoundary.Correct',
                               rejection='ThorBoundary.Rejects'))
