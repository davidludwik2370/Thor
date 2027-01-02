"""Build a separate Phase 3 workbench. Never install a draft as release evidence."""
from collections import Counter
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from verification.part_c import check as base
from verification.phase3 import bridges, completion_audit, definition_audit, library, tasks as proof_tasks
from verification.phase3.revision import revision, source_module

PIN = '9094cc7164a5f65f329f0781b32be984b20539bfcb3b7aa63a9aa7941dfd1d60'
MODULES = [
    'P3Revision', 'P3History', 'P3Storage', 'P3Authority', 'P3Control', 'P3Order', 'P3Meaning', 'P3Host', 'P3HostAlignment', 'P3HostPauses', 'P3HostTests', 'P3Pilot',
    'P3Rank', 'P3Cut', 'P3Argv', 'P3Commands', 'P3Physical', 'P3FrontendDeclarations', 'P3Frontend', 'P3Journal', 'P3Replay',
    'P3Receipt', 'P3Options', 'P3Collections', 'P3Native', 'P3Extraction', 'P3Surface', 'P3Interface', 'P3Entry', 'P3Input', 'P3Literal', 'P3Imports', 'P3Syntax', 'P3Walk', 'P3Bindings', 'P3Scope', 'P3Fair', 'P3Odin', 'P3Origins', 'P3Requests', 'P3SyntaxTests', 'P3BindingTests', 'P3Calibration', 'P3Diagnostic', 'P3Delivery', 'P3Send',
    'P3Load', 'P3Project', 'P3Inventory', 'P3Chain', 'P3Execution', 'P3Publish', 'P3Emission', 'P3Register',
]
TAIL = ['P3Extent', 'P3Bridges', 'P3Shipping', 'P3Root', 'P3Standalone', 'P3Witness', 'P3Launch', 'P3Statement', 'P3Consequence', 'P3Goals', 'P3Exact', 'P3Verdicts', 'P3VetConfiguration', 'P3VetConfigSource', 'P3VetReplay', 'P3Client', 'P3Corrections', 'P3Nodes', 'P3Attributes', 'P3EditRules', 'P3EditSyntax', 'P3Standard', 'P3Transfer', 'P3StandardTests', 'P3Paths', 'P3ClientTests', 'P3VetDelivery', 'P3VetConfigDelivery', 'P3VetQueue', 'P3VetReplayTests', 'P3EditProofs', 'P3EditedCommands', 'P3EditCases', 'P3Reference', 'P3ReferenceTests',
        'P3Flow','P3Discovery','P3Plan','P3Arena','P3Graph','P3TicketPool','P3Blocks','P3BlockSteps','P3FlowChecks','P3Work','P3BlockTests',
        'P3CallSyntax','P3Constants','P3Choice','P3Library','P3Types','P3Subscript','P3Arrangement','P3Arithmetic','P3Predicates','P3Capture','P3RichSyntax','P3RichPrintable','P3RichLayout','P3Operands','P3IterationParts','P3Gather','P3RichExpr','P3ServiceCalls','P3Zip','P3ConstantOutput','P3Decisions','P3Results','P3CallExpr','P3Owners','P3Promotion','P3Places','P3Iteration','P3CallBody','P3Access','P3SeriesRuntime','P3GatherRuntime','P3CallSteps','P3MapMachine','P3Clauses','P3Companion','P3PackageSyntax','P3Missing','P3Instances','P3Query','P3Stage','P3Policy','P3Schedule','P3ContractFrame','P3ContractCall','P3ContractCheck','P3Containers','P3RowSyntax','P3RowPaths','P3RowGate','P3RowMain','P3RowPlan','P3RowMachine','P3RowInterface','P3RowRoute','P3AttrUses','P3Allocation','P3PackageLink','P3WorkerLoans','P3WorkerPlan','P3WorkerSyntax','P3WorkerRuntime','P3ExactNumber','P3NumberSyntax','P3NumberPlan','P3NumberRuntime','P3Reviewed',
        'P3SameProject','P3HostBridge','P3HostBridgeTests','P3SourceRoute','P3SameProjectTests','P3SourceRouteTests','P3DefinitionCoverage','P3DefinitionCases','P3DefinitionTotal','P3CallProofs','P3CallTests','P3CallCases','P3PackageProofs','P3PackageTests','P3PackageCases','P3TypeProofs','P3InstanceTests','P3TypeCases','P3StageProofs','P3StageTests','P3StageCases',
        'P3CalibrationCases','P3ChoiceProofs','P3ChoiceTests','P3ChoiceCases','P3OwnerProofs','P3OwnerTests','P3OwnerCases','P3ReadOnlyCases',
        'P3AccessProofs','P3AccessSound','P3PermissionTests','P3PermissionCases','P3ScopeProofs','P3RenewTests','P3RenewCases',
        'P3Stops','P3SignedTests','P3SignedCases',
        'P3ContractProofs','P3ContractTests','P3ContractCases','P3ContractPaths',
        'P3RowEffects','P3ContainerTests','P3RelayProofs','P3RelayTests','P3RowTests','P3RowCases','P3RowTrace','P3RowTraceTests','P3Migration','P3MigrationTests','P3MigrationCases','P3Profile','P3Presentation','P3PresentationTests',
        'P3RowSound','P3AllResults','P3RowApplications','P3RowExecutionTests',
        'P3Installation','P3Services','P3Ordinary','P3OrdinaryTests','P3Joint','P3Availability','P3Floor','P3FloorDelivery','P3FloorTests','P3InstallationTests',
        'P3ProjectReplay','P3HostProject','P3CompanionProofs','P3CompanionCases','P3CompanionDelivery','P3PlaceProofs','P3PlaceTests','P3PlaceCases','P3PlaceInteractions','P3PlacePlan','P3PlaceDelivery',
        'P3Inspection','P3InspectionRoute','P3CallbackProofs','P3CallbackCases','P3CallbackDelivery','P3DefaultProofs','P3DefaultCases','P3DefaultDelivery',
        'P3QueryProofs','P3QueryCases','P3QueryDelivery',
        'P3DependentProofs','P3DependentCases','P3DependentDelivery',
        'P3CaptureProofs','P3CaptureCases','P3CaptureDelivery','P3CaptureEdit',
        'P3AttrProofs','P3AttrIntegrity','P3AttrEdits','P3AttrCases','P3AttrDelivery',
        'P3ConstantProofs','P3ConstantShape','P3ConstantImports','P3ConstantCases','P3ConstantDelivery','P3RichProofs','P3RichChains','P3RichCases','P3RichDelivery','P3ServiceProofs','P3ServiceCases','P3ServiceDelivery','P3GatherProofs','P3GatherCases','P3GatherDelivery','P3VetPath','P3VetEvidence','P3PathDelivery','P3PathCases','P3SeriesProofs','P3SeriesCases','P3SeriesDelivery','P3ZipProofs','P3ZipAccess','P3ZipCases','P3ZipDelivery','P3ArithmeticProofs','P3PredicateProofs','P3ArithmeticCases','P3ArithmeticBoundary','P3ArithmeticDelivery',
        'P3DecisionProofs','P3DecisionTrace','P3DecisionTests','P3DecisionCases','P3DecisionInteractions','P3DecisionBoundary',
        'P3PromotionProofs','P3PromotionCases','P3PromotionDelivery',
        'P3IterationProofs','P3IterationTrace','P3IterationCases','P3IterationBoundary','P3IterationDelivery',
        'P3ResultProofs','P3ResultTrace','P3ResultCases','P3ResultInteractions','P3ResultDelivery',
        'P3Driver','P3DriverProofs','P3DriverRoute','P3DriverImports','P3DriverFailure','P3ProcessJob','P3ChoiceCode','P3RuntimeCode','P3RuntimeSteps','P3PlanGraph','P3RealizePlan','P3PlanVolume','P3RealizeScalar','P3DriverCases','P3InspectionCases','P3MissingProofs','P3MissingCases','P3MissingApplication',
        'P3Resources','P3ResourceProofs','P3ResourceDelivery','P3Mirror','P3Projection','P3ResourceSend','P3MirrorRoute','P3MirrorTests',
        'P3Routing','P3RoutingProofs','P3RoutingCases','P3NativeFlags','P3NativeFlagCases','P3Envelope','P3EnvelopeRoute','P3EnvelopeCases','P3Mode','P3ModeCases','P3RealizeCases','P3Primary','P3PrimaryCases','P3PrimaryFields',
        'P3Provision','P3InstallInputs','P3InstallDelivery','P3Invoke','P3HostTrace','P3ProvisionCases',
        'P3ArenaProofs','P3ArenaDrain','P3ArenaHeap','P3ArenaCases','P3ArenaDelivery',
        'P3GraphScan','P3GraphWalk','P3GraphReserve','P3GraphTopology','P3GraphMemory',
        'P3GraphContract','P3GraphCases','P3GraphDelivery',
        'P3PacketReplay','P3CacheReplies','P3CacheInterface','P3CacheTests',
        'P3CacheTrace','P3CacheErasure','P3CacheOrders',
        'P3TicketProofs','P3TicketHistory','P3TicketCases','P3TicketBoundary','P3TicketDelivery',
        'P3MapProofs','P3MapEffect','P3MapShapes','P3MapTrace','P3MapCases','P3MapBoundary',
        'P3MapInterleave','P3MapDelivery','P3MapLocal','P3MapSafety',
        'P3Process','P3ProcessVet','P3ProcessHost','P3ProcessOrigin','P3ProcessDelivery','P3ProcessCases',
        'P3RetryPath','P3Child','P3OutputText','P3OutputNumber','P3OutputJson','P3OutputDecode',
        'P3NativePatch','P3DeclSyntax','P3DeclIndex','P3Remap','P3BackendNotes','P3ReportPolicy','P3NativeReplay','P3ChildAccount','P3ChildRoute','P3ReportProofs','P3Carry','P3ReportCommand',
        'P3PatchCases','P3RetryCases','P3OutputAccount','P3OutputCases','P3RemapProofs','P3RemapCases','P3DeclProofs','P3DeclCases','P3ReportCases','P3WorkerProofs','P3WorkerHistory','P3WorkerCases','P3WorkerDelivery',
        'P3Station','P3StationProofs','P3StationOrigin','P3StationCases',
        'P3StationHistory','P3StationCut','P3StationReplay','P3StationLedger','P3StationRoutes','P3HistoryCases',
        'P3NumberProofs','P3NumberLifetime','P3NumberCases','P3NumberControls','P3NumberDelivery',
        'P3Extension','P3ExtensionFields','P3ExtensionDelivery','P3ValueHash','P3ValueHashMachine',
        'P3ActiveSource','P3ExtensionTotal','P3GeneralSource','P3GeneralObservations','P3GeneralReuse','P3GeneralCases',
        'P3GeneralPlaces','P3GeneralPlaceCases',
        'P3GeneralStorage','P3GeneralCells','P3GeneralScopes','P3GeneralTypes','P3GeneralOutcomes','P3GeneralControls',
        'P3GeneralPermissions','P3GeneralScopeCases',
        'P3GeneralTerms','P3GeneralTermCases',
        'P3GeneralControl','P3GeneralExecution','P3GeneralOrder',
        'P3GeneralIndirect',
        'P3GeneralStatements','P3GeneralDeterminism','P3GeneralControlCases','P3GeneralExitCases',
        'P3GeneralLink','P3GeneralTree','P3GeneralRows','P3GeneralBinary','P3GeneralDigits','P3GeneralValues','P3GeneralEnumLayout','P3GeneralFloatOps','P3GeneralScalars','P3GeneralInlineScalar','P3GeneralTextHeader','P3GeneralHeaderRights','P3GeneralRecords','P3GeneralPromotion','P3GeneralRendered','P3GeneralNumeric','P3GeneralDecimal','P3GeneralNumericText','P3GeneralSearch','P3GeneralExtrema','P3GeneralSequence','P3GeneralGrow',
        'P3GeneralNested',
        'P3GeneralSpread','P3GeneralTargets','P3GeneralCore','P3GeneralClosure','P3GeneralLinkCases',
        'P3GeneralFormation','P3GeneralTyped','P3GeneralTypedCases',
        'P3GeneralDialect','P3GeneralMigration','P3GeneralDialectCases',
        'P3GeneralChoice','P3GeneralChoiceCases',
        'P3GeneralOption','P3GeneralOptionCases',
        'P3GeneralCollection','P3GeneralArithmetic','P3GeneralIteration','P3GeneralTable','P3GeneralAggregateCases',
        'P3GeneralNames','P3GeneralApplication','P3GeneralApplicationCases',
        'P3GeneralUsing','P3GeneralMemberCases',
        'P3GeneralLifetime','P3GeneralHistory','P3GeneralPure','P3GeneralAgreement','P3GeneralLifetimeCases',
        'P3GeneralExact','P3GeneralFormat','P3GeneralFormatDelivery','P3GeneralFormatDeliveryCases',
        'P3GeneralStage','P3GeneralService','P3GeneralServiceCases','P3GeneralLibraryCases',
        'P3GeneralPolicy','P3GeneralPolicyCases','P3GeneralOrigin','P3GeneralSafety','P3GeneralSafetyCases','P3GeneralJudgment',
        'P3GeneralParameterUse','P3GeneralFunctions','P3GeneralFunctionCases','P3GeneralReturnFrameCases',
        'P3GeneralContexts',
        'P3GeneralKeyOps',
        'P3GeneralGatherShape','P3GeneralGatherContent','P3GeneralGatherVisits','P3GeneralGatherFailure','P3GeneralGatherBacking','P3GeneralGatherCaptured','P3GeneralGatherCases',
        'P3GeneralOverlap','P3GeneralOverlapCases',
        'P3GeneralPackage','P3GeneralPackageCases',
        'P3GeneralWiring','P3GeneralWiringCases',
        'P3GeneralReference','P3GeneralReferenceCases',
        'P3GeneralUntyped','P3GeneralImportScope','P3GeneralSourceFiles','P3GeneralConstantGroups','P3GeneralNotices','P3GeneralHeaders','P3GeneralGeneric',
        'P3GeneralFormatCalls','P3GeneralHelpers','P3GeneralOperands','P3GeneralFallback','P3GeneralDecisions','P3GeneralCycle','P3GeneralDelivery','P3GeneralAggregateDelivery','P3GeneralDisplay',
        'P3GeneralNestedSurface','P3GeneralComprehend','P3GeneralHostScalar','P3GeneralFloatProofs','P3GeneralRetention','P3GeneralDeliveryProofs','P3GeneralAllocation','P3GeneralEnclosure',
        'P3GeneralQueries',
        'P3GeneralContractProjection','P3GeneralContractProgram',
        'P3GeneralRowCaller','P3GeneralRowProgram','P3GeneralSurface',
        'P3GeneralContractProofs',
        'P3GeneralContractAgreement','P3GeneralSurfaceCases','P3GeneralFixedCases','P3GeneralRecordCases','P3GeneralTextCases','P3GeneralPackCases','P3GeneralCycleCases','P3GeneralBranchCases',
        'P3GeneralRoutes','P3GeneralActualCases','P3GeneralDisplayCases','P3GeneralFallbackCases','P3GeneralSearchCases','P3GeneralIntersections','P3GeneralFlowCases','P3GeneralSpecialization','P3GeneralSpecializationCases','P3GeneralComprehendCases','P3GeneralKeyCases','P3GeneralGlobals','P3GeneralGlobalCases','P3GeneralImportCases','P3GeneralInitializerCases','P3GeneralDimensionCases',
        'P3GeneralGenericCases','P3GeneralIndirectCases','P3GeneralSlotCases','P3GeneralBundledCases','P3GeneralGenericLimits',
        'P3GeneralSDKCases','P3GeneralSDKLimits','P3GeneralMaterialized','P3GeneralConstExprCases','P3GeneralConstExprLimits','P3GeneralFileAgreement','P3GeneralFileCases','P3GeneralFieldProofs','P3GeneralFieldCases','P3GeneralFloatCases','P3GeneralFloatLimits','P3GeneralExtremaProofs','P3GeneralExtremaCases','P3GeneralExtremaLimits','P3GeneralViewProofs','P3GeneralViewCases','P3GeneralCopyProofs','P3GeneralCopyCases','P3GeneralReplayChecks','P3GeneralBigProofs','P3GeneralBigCases','P3GeneralBigLimits','P3GeneralLocalHost','P3GeneralLocalCases','P3GeneralLocalLimits','P3GeneralEmbeddedProofs','P3GeneralEmbeddedCases','P3GeneralEmbeddedLimits','P3GeneralNumericFields','P3GeneralNumberCases','P3GeneralNumberLimits','P3GeneralStaticBacking','P3GeneralLiteralCases','P3GeneralLiteralLimits','P3GeneralDeliveryCases','P3GeneralDeliveryLimits','P3GeneralLabelProofs','P3GeneralLabelCases','P3GeneralLabelLimits','P3GeneralSortProofs','P3GeneralSortCases','P3GeneralSortLimits','P3GeneralGrowProofs','P3GeneralGrowCases','P3GeneralGrowLimits','P3GeneralHelperProofs','P3GeneralHelperCases','P3GeneralHelperLimits',
        'P3GeneralAllocationProofs','P3GeneralAllocationCases','P3GeneralAllocationLimits','P3GeneralTextHeaderProofs','P3GeneralWriteProofs','P3GeneralTextHeaderCases','P3GeneralTextHeaderLimits',
        'P3GeneralAggregateDeliveryProofs','P3GeneralAggregateDeliveryCases','P3GeneralAggregateDeliveryLimits',
        'P3GeneralTypeProofs','P3GeneralTypeCases','P3GeneralTypeLimits',
        'P3GeneralLexicalProofs','P3GeneralLexicalCases','P3GeneralLexicalLimits','P3GeneralNominalProofs','P3GeneralNominalCases','P3GeneralNominalLimits',
        'P3GeneralPending',
        'P3GeneralGroupProofs','P3GeneralGroupCases','P3GeneralGroupLimits',
        'P3GeneralHeaderProofs','P3GeneralHeaderCases','P3GeneralHeaderLimits',
        'P3GeneralTraceLocation','P3GeneralTraceCases',
        'P3GeneralNoticeProofs','P3GeneralNoticeCases',
        'P3GeneralNoticeLimits',
        'P3GeneralRangeScopes',
        'P3GeneralBoundsMode','P3GeneralBoundsCases',
        'P3GeneralSpecializedBounds',
        'P3GeneralQueryProofs','P3GeneralQueryCases','P3GeneralQueryLimits',
        'P3GeneralQueryComposition',
        'P3GeneralFormatProofs','P3GeneralFormatCases','P3GeneralFormatLimits',
        'P3GeneralContractCases','P3GeneralContractEarlier','P3GeneralContractLimits',
        'P3GeneralNestedProofs','P3GeneralNestedCases','P3GeneralNestedLimits',
        'P3GeneralSpreadProofs','P3GeneralSpreadCases','P3GeneralSpreadLimits',
        'P3GeneralBlockVisibility',
        'P3GeneralRowOwners','P3GeneralRowOwnerCases',
        'P3GeneralRowAgreement','P3GeneralRowCallerCases',
        'P3GeneralRowCallerLimits',
        'P3GeneralRowBoundary',
        'P3GeneralRowTransfer','P3GeneralRowPlace','P3GeneralRowTransferCases',
        'P3GeneralRowDelivery','P3GeneralRowDeliveryCases',
        'P3GeneralRowBinding','P3GeneralRowBindingCall','P3GeneralRowBindingStore','P3GeneralRowBindingCommit','P3GeneralRowBindingCases',
        'P3GeneralPreservedBytes','P3GeneralReserve','P3GeneralReserveFrame','P3GeneralRowCapacity','P3GeneralRowStore','P3GeneralRowAppend','P3GeneralRowAttempt','P3GeneralRowRetry','P3GeneralRowListCases',
        'P3GeneralJoint','P3GeneralJointCases','P3GeneralJointExecution',
        'P3GeneralActivation','P3GeneralActivationCases','P3GeneralCallable',
        'P3GeneralDispatch','P3GeneralCallableCases',
        'P3GeneralEnumProofs','P3GeneralEnumCases','P3GeneralMixedFields','P3GeneralUsingCases','P3GeneralEnumLimits','P3GeneralEnumCode',
        'P3GeneralPublication','P3GeneralPublicationCases',
        'P3GeneralCommandLink','P3GeneralCommandCases',
        'P3GeneralChecking','P3GeneralCheckingCases',
        'P3GeneralConditions','P3GeneralConditionCases','P3GeneralWhere','P3GeneralWhereCases',
        'P3GeneralCallDepth','P3GeneralCallScope','P3GeneralCallScopeCases',
        'P3GeneralCallPolicy','P3GeneralCallPolicyCases',
        'P3GeneralSerialize','P3GeneralRestore','P3GeneralMaterialize','P3GeneralSerialCases',
        'P3GeneralListDescriptor','P3GeneralListBinding','P3GeneralListBindingCases',
        'P3GeneralListExitCases',
        'P3GeneralListPaths','P3GeneralListPathCases',
        'P3GeneralRecorded','P3GeneralRowOrigins','P3GeneralRowReplay',
        'P3GeneralRowSourceCases','P3GeneralRowAccounts','P3GeneralRowCoverage',
        'P3GeneralRowLedgerCases',
        'P3GeneralRowImages','P3GeneralRowStep','P3GeneralRowDestination',
        'P3GeneralRowStores','P3GeneralRowFromFiles','P3GeneralRowAtTransfer',
        'P3GeneralRowPlacementCases','P3GeneralRowStoreCases',
        'P3GeneralRowProgramSites','P3GeneralRowCallSites','P3GeneralRowCallBinding',
        'P3GeneralRowActuals','P3GeneralRowReached','P3GeneralRowDescriptorResult',
        'P3GeneralRowDelivered','P3GeneralRowCallerArgsCases','P3GeneralRowRepeatedCalls',
        'P3GeneralRowResize','P3GeneralRowFirstBlock','P3GeneralRowReserveHistory',
        'P3GeneralRowAllocated','P3GeneralRowGrowthCases','P3GeneralRowResizeControls',
        'P3GeneralOwnerFate','P3GeneralOwnerSettlement','P3GeneralRowLabels',
        'P3GeneralRowPrefixes','P3GeneralSettlementCases','P3GeneralRowEndToEnd',
        'P3GeneralBoundPlace','P3GeneralPlaceTraffic','P3GeneralSourcePlaceCases',
        'P3GeneralLocalHeader',
        'P3GeneralTraceOrigin','P3GeneralBindOrigin','P3GeneralOriginActions',
        'P3GeneralCallPacks','P3GeneralPublishOrigin','P3GeneralObserveCall',
        'P3GeneralCrossBacking','P3GeneralTraceCells','P3GeneralTracePrimitives',
        'P3GeneralTraceTree','P3GeneralTraceBorrow','P3GeneralTraceHandoff',
        'P3GeneralTraceFiles','P3GeneralTraceWalk','P3GeneralTraceDebts',
        'P3GeneralTraceExit','P3GeneralTraceSignature','P3GeneralTraceActivation',
        'P3GeneralTracePrefixes','P3GeneralTraceDuties','P3GeneralTraceRoundTrip',
        'P3GeneralTraceSource','P3GeneralTraceOwnedCases','P3GeneralTraceViewCases',
        'P3GeneralTraceGuardCases','P3GeneralBackingCases','P3GeneralTraceControlCases',
        'P3GeneralTraceWholeCases',
        'P3GeneralTraceCoverage',
        'P3GeneralTraceArguments',
        'P3GeneralTraceRowHeader','P3GeneralTraceRelocation','P3GeneralTraceRowSource',
        'P3GeneralTraceGrowthCases',
        'P3GeneralTraceQualifier','P3GeneralTraceQualifierCases',
        'P3GeneralTracePermissions','P3GeneralTracePermissionCases','P3GeneralMixedHeaders',
        'P3GeneralMixedSyntax','P3GeneralMixedPlans','P3GeneralMixedArguments',
        'P3GeneralMixedMachine','P3GeneralMixedHistory','P3GeneralMixedPrefixes',
        'P3GeneralMixedCoverage','P3GeneralMixedFacts','P3GeneralMixedCommands',
        'P3GeneralMixedCases','P3GeneralMixedControls','P3GeneralMixedTraffic',
        'P3GeneralMixedSelection',
        'P3GeneralLoanEvents','P3GeneralLoanDuration','P3GeneralLoanInputs',
        'P3GeneralLoanOutputs','P3GeneralLoanFrame','P3GeneralLoanVisits',
        'P3GeneralDebtRelease','P3GeneralDebtInputs','P3GeneralDebtResults',
        'P3GeneralDebtFrame','P3GeneralDebtCalls','P3GeneralDebtCases',
        'P3GeneralLoanCases','P3GeneralLoanControls','P3GeneralLoanOrderCases',
        'P3GeneralDebtControls',
        'P3GeneralMixedPositions','P3GeneralMixedBoundary','P3GeneralMixedMeasure',
        'P3GeneralMixedClaims','P3GeneralMixedJoined','P3GeneralMixedJoinedSource',
        'P3GeneralMixedJoinedCases','P3GeneralMixedJoinedControls',
        'P3GeneralMixedPublication','P3GeneralMixedAttachments','P3GeneralMixedResumption',
        'P3GeneralMixedPublicationCases','P3GeneralMixedPublicationControls',
        'P3GeneralMixedSourceArguments',
        'P3GeneralMixedChoiceCases','P3GeneralMixedChoiceControls','P3GeneralMixedGuardReturn',
        'P3GeneralMixedGuardBinding','P3GeneralMixedParents','P3GeneralMixedGuardControls',
        'P3GeneralMixedGuardArguments','P3GeneralMixedParentSelection','P3GeneralMixedParentCases',
        'P3GeneralProductLayout','P3GeneralProductValues','P3GeneralProductExchange',
        'P3GeneralProductProgram','P3GeneralProductCells','P3GeneralProductActions',
        'P3GeneralProductSlotOps','P3GeneralProductMachine',
        'P3GeneralProductHistory','P3GeneralProductBoundary','P3GeneralProductEvidence',
        'P3GeneralProductPositions','P3GeneralProductSource','P3GeneralProductCommands',
        'P3GeneralProductCases','P3GeneralProductTransfers','P3GeneralProductControls',
        'P3GeneralProductOrder','P3GeneralProductCommandCases',
        'P3GeneralProductInteractions',
        'P3GeneralProductRoutes',
        'P3GeneralProductCellLaws','P3GeneralProductResultPlaces','P3GeneralProductUnwind',
        'P3GeneralProductNamedCases','P3GeneralProductNamedCopies','P3GeneralProductReplaced',
        'P3GeneralProductNamedControls','P3GeneralProductNamedBlame',
        'P3GeneralProductReadback',
        'P3GeneralBundleSyntax','P3GeneralBundleProgram','P3GeneralBundleCases',
        'P3GeneralCallbackBinding','P3GeneralParameterUseCases',
        'P3GeneralFoldLayout','P3GeneralFoldLayoutCases','P3GeneralFoldInputs','P3GeneralFoldSyntax',
        'P3GeneralFoldRoute','P3GeneralAdmission','P3GeneralContractPorts','P3GeneralEntry',
        'P3GeneralFoldRouteCases','P3GeneralFoldEffects','P3GeneralFoldEffectCases',
        'P3GeneralFoldActive','P3GeneralFoldOrigin','P3GeneralFoldFootprint','P3GeneralFoldOriginCases','P3GeneralFoldFootprintCases','P3GeneralEntryCases',
        'P3GeneralContractPortCases',
        'P3GeneralServiceCall','P3GeneralServiceCallCases',
        'P3GeneralZip','P3GeneralZipCases',
        'P3GeneralFoldTypes','P3GeneralFoldTypeCases',
        'P3GeneralFoldInference','P3GeneralVariadic','P3GeneralFoldRanks',
        'P3GeneralFoldInferenceCases','P3GeneralVariadicCases',
        'P3GeneralCandidates','P3GeneralCandidateCases','P3GeneralFoldCall',
        'P3GeneralFoldResult','P3GeneralFoldCases','P3GeneralContinuation','P3GeneralContinuationCases',
        'P3GeneralPlacement','P3GeneralPlacementCases',
        'P3GeneralGuards','P3GeneralGuardCases',
        'P3GeneralCatalog','P3GeneralCatalogCases','P3GeneralPrerequisites',
        'P3GeneralAgenda','P3GeneralAgendaCases',
        'P3GeneralFileRules','P3GeneralFileRuleCases',
        'P3GeneralNameRules','P3GeneralNameRuleCases',
        'P3GeneralLocalWhen','P3GeneralLocalWhenCases',
        'P3GeneralRequestKey','P3GeneralRequestKeyCases',
        'P3GeneralMixedRule','P3GeneralMixedRuleCases',
        'P3GeneralRequestPlan','P3GeneralRequestPlanCases',
        'P3GeneralWorkerFields','P3GeneralWorkerFieldCases',
        'P3GeneralSourceTypeEquality',
        'P3GeneralSourceEquations','P3GeneralSourceEquationCases',
        'P3GeneralInlineStorage','P3GeneralInlineAddress','P3GeneralInlinePath',
        'P3GeneralPlaceUse','P3GeneralPlaceUseCases',
        'P3GeneralInlinePathCases','P3GeneralInlineBacking','P3GeneralInlineBackingCases',
        'P3GeneralSourceInput','P3GeneralSourceSelection','P3GeneralSourceDeclarations',
        'P3GeneralSourceSDK','P3GeneralSourceCatalog','P3GeneralSourceSDKOrigin',
        'P3GeneralSourceInputCases','P3GeneralSourceCursor',
        'P3GeneralSourceLookup','P3GeneralSourceCursorCases','P3GeneralSourceAssembly',
        'P3GeneralSourceAccess','P3GeneralSourceAssemblyCases',
        'P3GeneralSourceCalls','P3GeneralSourceEntry','P3GeneralSourceStructure',
        'P3GeneralSourceOperators','P3GeneralSourceArms','P3GeneralSourceConstants',
        'P3GeneralSourceRest',
        'P3GeneralSourceLayout','P3GeneralSourceRouting',
        'P3GeneralSourceFeatures',
        'P3GeneralSourceFields','P3GeneralSourceProbes',
        'P3GeneralSourceTypePatterns','P3GeneralSourceMembers',
        'P3GeneralSourceCompounds','P3GeneralSourcePorts','P3GeneralSourceInline',
        'P3GeneralSourceOrdered',
        'P3GeneralSourceSpecialize','P3GeneralSourceFormation',
        'P3GeneralSourceTypes','P3GeneralSourceProgram','P3GeneralSourceProgramCases',
        'P3GeneralSourceWhen','P3GeneralSourceWhenCases','P3GeneralSourceTypeCases',
        'P3GeneralSourceProbeCases',
        'P3GeneralSourceDependentCases',
        'P3GeneralSourceDirect','P3GeneralSourceDirectCases','P3GeneralSourceLink',
        'P3GeneralSourceArrayStorage',
        'P3GeneralSourcePatterns','P3GeneralSourceOptional',
        'P3GeneralSourceViews',
        'P3GeneralSourceBuffers',
        'P3GeneralSourceAddress',
        'P3GeneralSourceColumns',
        'P3GeneralSourceInterpolation',
        'P3GeneralSourcePrinting',
        'P3GeneralSourceArrayOperations',
        'P3GeneralSourceSelections','P3GeneralSourceUnwrap',
        'P3GeneralSourceSwitchSource',
        'P3GeneralSourceArraySurface',
        'P3GeneralSourceChoose',
        'P3GeneralSourceArguments',
        'P3GeneralSourceFormats',
        'P3GeneralSourceOperands','P3GeneralSourceOperandCases',
        'P3GeneralSourceLocal','P3GeneralSourcePath','P3GeneralSourceLocalCases',
        'P3GeneralSourceLayoutCases',
        'P3GeneralSourceStatic','P3GeneralSourceStatements','P3GeneralSourceBindings','P3GeneralSourceAssignment',
        'P3GeneralSourceResults','P3GeneralSourceSwitch',
        'P3GeneralSourceIntervals','P3GeneralSourceArrayIteration',
        'P3GeneralSourceGather',
        'P3GeneralSourceGatherScope','P3GeneralSourceGatherRun','P3GeneralSourceGatherSequence',
        'P3GeneralSourceGatherEntries','P3GeneralSourceSets',
        'P3GeneralSourcePromotion','P3GeneralSourceQueryFaults',
        'P3GeneralSourceBodies','P3GeneralSourceBodyCases',
        'P3GeneralSourceProviders','P3GeneralSourceViewAccess',
        'P3GeneralSourceGraph','P3GeneralSourceGraphCases',
        'P3GeneralSourceOperatorCases',
        'P3GeneralSourceExecutionCases',
        'P3GeneralSourceBindingCases',
        'P3GeneralSourceStorageCases',
        'P3GeneralSourceRequests','P3GeneralSourceProtocol','P3GeneralSourceProtocolCases',
        'P3GeneralSourceInstances',
        'P3GeneralSourceChecks','P3GeneralSourceWritten',
        'P3GeneralSourceObligations','P3GeneralSourceCheckCases',
        'P3GeneralSourceOpenings',
        'P3GeneralSourceActions','P3GeneralSourceContractPorts','P3GeneralSourceContractScope',
        'P3GeneralSourceContracts',
        'P3GeneralSourceContainer',
        'P3GeneralSourceContainerCalls','P3GeneralSourceContainerReview',
        'P3GeneralSourceReview','P3GeneralSourceContractReview',
        'P3GeneralSourceReviewCases',
        'P3GeneralSourceDefaults','P3GeneralSourceDefaultCases',
        'P3GeneralSourceOrder','P3GeneralSourceLifecycle','P3GeneralSourceLifecycleCases',
        'P3GeneralSourceInterface','P3GeneralSourceData','P3GeneralSourceProcess','P3GeneralSourceResponse',
        'P3GeneralSourceObservation','P3GeneralSourceResponseCases',
        'P3GeneralSourceDemand','P3GeneralSourceReadiness','P3GeneralSourceDelivery',
        'P3GeneralSourceStartupFaults','P3GeneralSourceJobs','P3GeneralSourceDispatch',
        'P3GeneralSourceSample','P3GeneralSourceRebinding',
        'P3GeneralSourceInitializers','P3GeneralSourcePrerequisites',
        'P3GeneralSourceArgumentStage','P3GeneralSourceArgumentFocus','P3GeneralSourceRefinement',
        'P3GeneralSourceDeadline',
        'P3GeneralSourceCompiled',
        'P3GeneralSourceJobCases','P3GeneralSourceSDKCases',
        'P3GeneralSourceMemberCases',
        'P3GeneralSourceWriteCases',
        'P3GeneralSourceEffectCases',
        'P3GeneralSourceUsingCases',
        'P3GeneralSourceFeatureCases',
        'P3GeneralSourceAddressCases',
        'P3GeneralSourceCoordCases',
        'P3GeneralSourceProbeRunCases','P3GeneralSourceGroupCases',
        'P3GeneralSourceGroupPortCases',
        'P3GeneralSourceVariadicGroupCases',
        'P3GeneralSourceScalarConversionCases',
        'P3GeneralSourceOpeningCases',
        'P3GeneralSourceImportCases','P3GeneralSourcePlacementCases',
        'P3GeneralSourceDataWitness','P3GeneralSourceDataCases','P3GeneralSourceStartupCases',
        'P3GeneralSourceInitializationCases','P3GeneralSourceResultGroups',
        'P3GeneralSourceDependentRequestCases',
        'P3GeneralSourceInstanceCases','P3GeneralSourceInstanceRunCases',
        'P3GeneralSourceMixedGroupCases',
        'P3GeneralSourcePatternGroupCases',
        'P3GeneralSourceSpecializedGroupCases',
        'P3GeneralSourceValueParameterCases',
        'P3GeneralSourceArgumentStageCases',
        'P3GeneralSourceArgumentCommandCases','P3GeneralSourceArgumentGuardCases',
        'P3GeneralSourceArgumentInstanceCases',
        'P3GeneralSourceCallbackCases',
        'P3GeneralSourceInitialCases',
        'P3GeneralSourceSwitchCases','P3GeneralSourceSwitchValueCases','P3GeneralSourceStaticValueCases',
        'P3GeneralSourceStaticStatementCases',
        'P3GeneralSourceOptionalCases','P3GeneralSourceExitCases',
        'P3GeneralSourceStoredCases','P3GeneralSourceProviderCases','P3GeneralSourcePortCases',
        'P3GeneralSourceExaminedCases','P3GeneralSourceHeaderCases',
        'P3GeneralSourceQueryInstanceCases',
        'P3GeneralSourceIndexedQueryCases','P3GeneralSourcePortInstanceCases',
        'P3GeneralSourceColumnCases',
        'P3GeneralSourceServiceCases',
        'P3GeneralSourceRestCases',
        'P3GeneralSourceIntervalCases',
        'P3GeneralSourceArrayCases','P3GeneralSourceArrayJobCases',
        'P3GeneralSourceCollectionCases','P3GeneralSourceViewCases',
        'P3GeneralSourceGatherCases','P3GeneralSourceGatherCommandCases',
        'P3GeneralSourceSetCases',
        'P3GeneralSourceViewAccessCases','P3GeneralSourceViewIterationCases',
        'P3GeneralSourceBufferCases','P3GeneralSourceScopeCases',
        'P3GeneralSourceBufferTraceCases','P3GeneralSourceBufferPolicyCases',
        'P3GeneralSourceInterpolationCases',
        'P3GeneralSourceFormatCases',
        'P3GeneralSourceContractCases','P3GeneralSourceContractRunCases',
        'P3GeneralSourceContainerCases','P3GeneralSourceContainerCallCases',
        'P3GeneralSourceServices','P3GeneralSourceShareTypes','P3GeneralSourceShareRead','P3GeneralSourceShareState',
        'P3GeneralSourceShareInvoke','P3GeneralSourceShareScope','P3GeneralSourceShareReview','P3GeneralSourceShareCases',
        'P3GeneralSourceWorkRead','P3GeneralSourceWorkSchedule','P3GeneralSourceWorkLoans','P3GeneralSourceWorkLanes',
        'P3GeneralSourceWorkScope','P3GeneralSourceWorkReview','P3GeneralSourceWorkCases',
        'P3GeneralSourceArenaState','P3GeneralSourceArenaScope','P3GeneralSourceArenaRead','P3GeneralSourceArenaCases',
        'P3GeneralSourceServiceFixture',
        'P3GeneralSourceObjects','P3GeneralSourceObjectScan','P3GeneralSourceObjectRegions','P3GeneralSourceObjectCopy',
        'P3GeneralSourceObjectRead','P3GeneralSourceObjectCases','P3GeneralSourceObjectViewCases',
        'P3GeneralSourcePMapShape','P3GeneralSourcePMapRead','P3GeneralSourcePMapTeam','P3GeneralSourcePMapCases',
        'P3GeneralSourceHashLayout','P3GeneralSourceHashContent','P3GeneralSourceHashRead','P3GeneralSourceHashCases',
        'P3GeneralSourceAudit','P3GeneralSourceAuditCases',
        'P3GeneralSourceTiming','P3GeneralSourceTimingCases',
        'P3GeneralSourceCommands','P3GeneralSourceCommandCases',
        'P3GeneralSourceArgumentDepth','P3GeneralSourceArgumentDepthCases',
        'P3GeneralSourceQueryReading','P3GeneralSourceQueryDirectiveCases',
        'P3GeneralSourceLiteralCases','P3GeneralSourceTableParameterCases',
        'P3GeneralSourceExpansionQueryCases',
        'P3GeneralSourceQueryDecision','P3GeneralSourceQueryDecisionCases',
        'P3GeneralSourceInlineDecision','P3GeneralSourceInlineCases',
        'P3GeneralSpecPorts','P3GeneralSpecBindings','P3GeneralSpecDefaults','P3GeneralSpecVisits','P3GeneralSpecSorted','P3GeneralSpecOperators','P3GeneralSpecNumbers','P3GeneralSpecContexts','P3GeneralSpecSelection','P3GeneralSpecForms','P3GeneralSpecEffects','P3GeneralSpecPhases','P3GeneralSpecContracts','P3GeneralSpecCustody','P3GeneralSpecKernel','P3GeneralSpecStructural','P3GeneralSpecBranches','P3GeneralSpecApplications','P3GeneralSpecExpressions','P3GeneralSpecCollections','P3GeneralSpecSurface','P3GeneralSpecComposition','P3GeneralSpecEntry','P3GeneralSpecProgram','P3GeneralSpecOutcomes','P3GeneralSpecCases',
        'P3FinalClaim','P3FinalClaimCases','P3FinalFiles','P3FinalFilesCases','P3FinalScopes','P3FinalScopesCases','P3FinalWritten','P3FinalOperands','P3FinalSyntax','P3FinalSyntaxCases','P3FinalSignatures',
        'P3FinalSignatureCases',
        'P3FinalHeaders',
        'P3FinalTrials',
        'P3FinalCallbacks',
        'P3FinalCallbackCases',
        'P3FinalStatic',
        'P3FinalSchedule',
        'P3FinalScheduleCases',
        'P3FinalValues',
        'P3FinalActivations',
        'P3FinalExecution',
        'P3FinalStorage',
        'P3FinalEntry',
        'P3FinalEntryCases',
        'P3FinalDiagnostics',
        'P3FinalLink',
        'P3FinalSource',
        'P3FinalOdin',
        'P3FinalPlatform',
        'P3FinalStation',
        'P3FinalShipped',
        'P3FinalEnvironment',
        'P3ExternalExecution',
        'P3ExternalContracts',
        'P3Deployment',
        'P3RustOperations',
        'P3OdinOperations',
        'P3RevisionObserver',
        'P3RevisionLink',
        'P3FinalStatement',
        'P3FinalBindingCases',
        'P3FinalAuditCases',
        'P3GeneralSourceWrittenCases',
        'P3GeneralSourceExactCases',
        'P3GeneralSourceGrowthCases','P3GeneralSourceGrowthPolicyCases','P3GeneralSourceGrowthTraceCases',
        'P3GeneralSourceArrayBoundsCases','P3GeneralSourceViewBoundsCases',
        'P3GeneralBinaryCases',
        'P3ValueHashCases','P3ValueHashDelivery']
need = base.need


def verify_files():
    counts = Counter(MODULES + TAIL)
    duplicates = sorted(name for name, count in counts.items() if count > 1)
    need(not duplicates, f'Duplicate module registration {duplicates}')
    generated = {'P3Bridges', 'P3Goals'}
    missing = generated.difference(counts)
    need(not missing, f'Missing generated module registration {sorted(missing)}')
    expected = set(counts) - generated
    found = {p.stem for p in HERE.glob('*.lean')}
    need(expected == found, f'Unreviewed module change {sorted(found ^ expected)}')
    # Incremental builds may already contain a later import. Do not
    # allow that to hide a broken registration order in a clean run.
    pending = set(MODULES + TAIL)
    for name in MODULES + TAIL:
        if name in found:
            code = (HERE / (name + '.lean')).read_text()
            needed = pending.intersection(re.findall(r'^import[ \t]+(\w+)', code, re.M))
            need(not needed, f'{name} requires earlier imports {sorted(needed)}')
        pending.remove(name)


def require_complete():
    # No draft, zero count or edited JSON file constitutes a kernel proof.
    raise ValueError('Incomplete production definitions. The independent documented '
                     'deployment, Rust and Odin primitives remain unbound. The production declaration '
                     'still has an open observer and 28 open proofs.')



def foundation():
    review, src, tasks, work = base.preflight(PIN)
    bodies = base.submissions(tasks)
    need({n for n, t in tasks.items() if t['kind'] == 'leaf'} == set(bodies),
         'incomplete Phase 2 handoff')
    prefix, tail = src.split('--! D2 binding\n', 1)
    need(prefix.count('--!') == 100 and len(bodies) == 70, 'wrong Phase 2 boundary')
    return (base.assemble(prefix + base.FOOT, tasks, bodies),
            '--! D2 binding\n' + tail, review, tasks, work)


def lean(root, search, name, code):
    (root / (name + '.lean')).write_text(code)
    # The proof pool already runs independent modules in parallel. Avoid
    # simultaneously elaborating several costly reductions inside each one.
    threads = ['-j1'] if sys.platform == 'darwin' else []
    base.run(['lean', *threads, '-DwarningAsError=true', '-o', name+'.olean', str(root / (name+'.lean'))],
             root, search)


def compile_group(root, search, sources, jobs):
    graph = library.dependencies(sources)
    def compile_one(name):
        lean(root, search, name, sources[name])
        print(f'{name} checked', flush=True)
    # Large kernel computations dominate the cost of many example suites.
    # This hint changes only which ready module starts first.
    costs = {name: 1 + code.count('decide +kernel') for name, code in sources.items()}
    library.schedule(graph, compile_one, jobs, costs)


def foundation_sources(root, src, items):
    shutil.copytree(HERE / 'fixtures', root / 'fixtures')
    for example in ('no_alloc', 'pure_callbacks', 'pure_calls', 'implicit_returns', 'extrema', 'switch_comparisons', 'comprehensions', 'big_runtime', 'big_operators', 'big_comptime', 'big_numbers'):
        shutil.copyfile(ROOT / 'examples' / example / 'demo.thor', root / f'{example}.thor')
    shutil.copyfile(ROOT / 'examples/imports/demo.thor', root / 'imports-main.thor')
    shutil.copyfile(ROOT / 'examples/imports/selected.thor', root / 'imports-selected.thor')
    shutil.copyfile(ROOT / 'examples/scoped_owners/main.thor', root / 'scoped_owners.thor')
    shutil.copyfile(ROOT / 'examples/switch-results/demo.thor', root / 'switch-results.thor')
    (root / 'rust').mkdir()
    shutil.copyfile(ROOT/'rust/src/driver_plan.rs', root/'rust/driver_plan.rs')
    return {'P3Source': source_module(ROOT, items),
            'Kernel': base.read(base.HERE / 'Kernel.lean').decode(),
            'PhaseTwo': src,
            **{m: base.read(HERE/(m+'.lean')).decode() for m in MODULES}}


def compile_clean(root, search, src, items, jobs=4):
    compile_group(root, search, foundation_sources(root, src, items), jobs)


def sheet():
    from verification.phase3 import handoff
    _, tail, review, table, work = foundation()
    report = base.coverage()
    definition_audit.audit(report)
    return handoff.inventory(tail, review, table, work, report)


def production_inventory():
    return json.loads(base.read(HERE/'production-inventory.json'))


def check_production_slots(report, slots):
    need(report['schema'] == 3 and report['proved'] is False and report['proof_only'] is False,
         'A production rehearsal cannot count as proof or a proof-only handoff')
    need(report['external_input'] == {
        'name': 'documented', 'type': 'Production.Standard.Final.ReferenceRules',
        'adapter': 'Production.Standard.Final.Binding.documented',
        'primitives': 'Production.Standard.Final.Binding.Imports',
        'binding': None, 'required': ['deployment', 'rust', 'odin']},
        'Review the independent external binding')
    need(report['recipes'] == ['offline', 'source', 'bundle', 'development'],
         'Review the production build recipes')
    need(report['statement'] == 'Production.Standard.Final.ProductionStatement'
         and report['target'] == 'Production.Standard.Final.Reviewed.compilerCorrect'
         and report['template'] == 'production-theorem.lean.in', 'Unexpected production target')
    need(report['open_witness'] == 'observer' and len(slots) == len(set(slots)) == 29
         and slots == [report['open_witness'], *report['open_proofs']],
         'Production proof inventory disagrees with the Lean declaration')


def check_production_draft(root, search):
    # Elaborate under a rigid local, without exporting a universal theorem.
    report = production_inventory()
    template = base.read(HERE/'production-signature.lean.in').decode()
    marker = '--! production declaration'
    need(template.count(marker) == 1, 'Missing production declaration slot')
    source = base.read(HERE/'production-theorem.lean.in').decode()
    path = root/'P3ProductionDraft.lean'
    draft = template.replace(marker, source)
    path.write_text(draft)
    result = base.run(['lean','-DwarningAsError=true',path.name],root,search)
    rows = [line.removeprefix('B10 slots ') for line in result.splitlines()
            if line.startswith('B10 slots ')]
    need(len(rows) == 1, 'Missing or ambiguous production signature check')
    check_production_slots(report, json.loads(rows[0]))
    completion_audit.check_signature_controls(root, search, draft)
    print('B10 checked one observer across four recipes and 28 open proof slots. '
          'External primitives unbound. No theorem exported.')


def inspect(root, search, modules):
    from verification.phase3 import core_controls, worksheet
    core_controls.check(root, search)
    # Import only the public proposition for the dependency inventory. The
    # proof worksheets and the rest of the review are independent of it.
    (root/'P3ClaimInventory.lean').write_bytes(base.read(HERE/'claim-inventory.lean.in'))
    print(base.run(['lean','-DwarningAsError=true','-o','P3ClaimInventory.olean',
                    'P3ClaimInventory.lean'],root,search),end='')
    for name, template in [('P3BindingInventory', 'claim-bindings.lean.in'),
                           ('P3EnvironmentInventory', 'environment-bindings.lean.in'),
                           ('P3ContractInventory', 'contract-bindings.lean.in'),
                           ('P3DeploymentInventory', 'deployment-bindings.lean.in'),
                           ('P3OperationInventory', 'operation-bindings.lean.in'),
                           ('P3RevisionInventory', 'revision-bindings.lean.in')]:
        (root / (name+'.lean')).write_bytes(base.read(HERE/template))
        print(base.run(['lean','-DwarningAsError=true',name+'.lean'],root,search),end='')
    items = revision(ROOT, json.loads(base.read(base.LOCK)))
    completion_audit.verify(root, search, production_inventory(), items)
    check_production_draft(root, search)
    modules = [*modules, *completion_audit.MODULES, *completion_audit.BINDINGS,
               *completion_audit.RULES]
    lean(root, search, 'P3Sheet', worksheet.render(sheet()))
    lean(root, search, 'P3OrdinarySheet', worksheet.ordinary())
    lean(root, search, 'P3ClaimSheet', worksheet.claim())
    lean(root, search, 'P3ContactSheet', worksheet.contact())
    modules = [*modules, 'P3Sheet', 'P3OrdinarySheet', 'P3ClaimSheet', 'P3ContactSheet']
    code = ''.join(f'import {m}\n' for m in modules)
    code += base.read(HERE / 'audit.lean.in').decode()
    code += '\nrun_meta checkRoots ['+', '.join('`'+m for m in modules)+']\n'
    (root/'P3Inspect.lean').write_text(code)
    print(base.run(['lean','-DwarningAsError=true','P3Inspect.lean'],root,search),end='')


def compare_sources(search):
    text = base.run([sys.executable, str(HERE/'surface_audit.py')], ROOT, search, timeout=220)
    results = json.loads(text)
    gaps = [name for name, state in results['routes'].items()
            if state not in {'surface', 'prior', 'agree'}]
    print('Source comparisons', results['counts'], flush=True)
    print('Finite replay and gaps', results['observation_counts'], flush=True)
    print('Open comparisons', gaps, flush=True)
    print('General reader gaps with prior evidence', results['prior_only']['by_stop'], flush=True)
    print('Separate fixture setups', len(results['skipped']), flush=True)
    bundled = results['bundled']
    print('Bundled source comparisons', bundled['counts'], flush=True)
    print('Bundled replay and gaps', bundled['observation_counts'], flush=True)
    print('Bundled expected outputs checked', bundled['compared_output'], flush=True)
    print('Unresolved bundled sources by first missing judgment', bundled['stops'], flush=True)
    print('Separate example setups', bundled['skipped'], flush=True)


def compare_packets(search):
    return base.run([sys.executable, str(HERE/'diagnostic_packets.py'), '--with-odin'],
                    ROOT, search, timeout=420)


def check(fresh=False, packets=False, *, jobs=4, with_selected=False, shared=None):
    verify_files()
    src, tail, review, tasks, work = foundation()
    report = base.coverage()
    base.compare(review['routing'], base.routes(work, report), 'production routes')
    base.need(not (shared and fresh), 'choose either a fresh build or the suite library')
    cache = shared or base.prepare(fresh)
    with tempfile.TemporaryDirectory(prefix='.phase3-', dir=cache.parent) as t:
        root = Path(t)
        search = str(root) + os.pathsep + str(cache)
        if not shared:
            print(f'Checking {len(library.extension())} additional proof modules', flush=True)
            library.extra(root, search, jobs)
        sources = foundation_sources(root, src, revision(ROOT,review))
        sources['P3Index'] = library.index_module(review, report)
        for name in TAIL:
            if name == 'P3Bridges':
                code = bridges.module(tail, tasks)
            elif name == 'P3Goals':
                code = proof_tasks.module(tail, tasks)
            else:
                code = base.read(HERE/(name+'.lean')).decode()
            sources[name] = code
        audits = completion_audit.sources()
        need(sources.keys().isdisjoint(audits), 'Duplicate audit module')
        sources.update(audits)
        compile_group(root, search, sources, jobs)
        inspect(root, search, ['PhaseTwo','P3Source','ThorJoinPlan',*MODULES,'P3Index',*TAIL])
        if with_selected:
            from verification.practical import (
                call_proof, cleanup_proof, function_proof, hardening_proof, safety_proof,
                selected, storage_proof, verdict_proof,
            )
            selected.check_current(root, search, grid=shared/'grid' if shared else None)
            storage_proof.check_current(root, search, jobs=jobs)
            cleanup_proof.check_current(root, search, jobs=jobs)
            call_proof.check_current(root, search, jobs=jobs)
            function_proof.check_current(root, search, jobs=jobs)
            verdict_proof.check_current(root, search, jobs=jobs)
            safety_proof.check_current(root, search, jobs=jobs)
            hardening_proof.check_current(root, search, jobs=jobs)
        compare_sources(search)
        if packets:
            print(compare_packets(search), end='')
        revision(ROOT,review)
    print('Development only. Production instantiation is incomplete.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh', action='store_true')
    parser.add_argument('--require-complete', action='store_true')
    parser.add_argument('--goals', action='store_true', help='print Lean statement file without compiling it')
    sheets = parser.add_mutually_exclusive_group()
    sheets.add_argument('--production-inventory', action='store_true',
                        help='print the audited production draft inventory and binding status')
    sheets.add_argument('--claim-worksheet', action='store_true',
                        help='print the 17 proof holes for the shipped compiler at one fixed installation')
    sheets.add_argument('--ordinary-worksheet', action='store_true',
                        help='print the six draft tasks for settled build, run and vet inputs')
    sheets.add_argument('--worksheet', action='store_true',
                        help='print the draft proof worksheet with placeholder bodies, never release evidence')
    sheets.add_argument('--with-packets', action='store_true',
                        help='also compare the Lean decoder with Rust and real local Odin diagnostics')
    args = parser.parse_args()
    try:
        if args.require_complete:
            require_complete()
        if args.production_inventory:
            print(json.dumps(production_inventory(), indent=2))
        elif args.claim_worksheet:
            from verification.phase3 import worksheet
            print(worksheet.claim(draft=True))
        elif args.ordinary_worksheet:
            from verification.phase3 import worksheet
            print(worksheet.ordinary(draft=True))
        elif args.worksheet:
            from verification.phase3 import worksheet
            print(worksheet.render(sheet(), draft=True))
        elif args.goals:
            _, tail, _, table, _ = foundation()
            print(proof_tasks.module(tail,table))
        else:
            check(args.fresh, args.with_packets)
    except ValueError as e:
        sys.exit(str(e))
