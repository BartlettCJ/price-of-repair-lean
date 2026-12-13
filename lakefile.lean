import Lake
open Lake DSL

package SweepProofs where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib SweepProofs where
  roots := #[`Routing, `TagRouting, `OneSets, `Gates, `Compiler, `Cells, `Layout, `EdgeLogic, `TagFault, `TagProgram, `RouteProof, `OneSafety, `Packing, `PackingLayers, `OneFamily, `OneExec, `Memory, `Register, `OneFixed, `MemoryAttack, `ResetLower, `FlagLower, `MemoryLower, `IsoCube, `IsoProfile, `IsoRecurrence, `Iso, `MemoryUpper, `Capacity, `OneWidth, `PackingVolume, `GrowthEntropy, `CapacityUpper, `Attainment, `GrowthRatio, `GrowthSlotsLoss, `GrowthSlots, `CapacityLimit, `ExactCapacity, `MultiRouteSets, `MultiRouteCube, `ThirtyTwo, `MultiRoute, `FaultLayers, `MultiGrade, `MultiPhysicalWalk, `MultiStage, `MultiPhysical, `MultiCircuit, `MultiGrowthSlots, `MultiGrowth, `Threshold, `Readout, `RepairProofs, `SweepBase, `SweepFrames, `SweepFree, `SweepGrowthTags, `SweepCount, `SweepClock, `SweepPaths, `SweepPhysLayout, `SweepPhysWalk, `SweepPhysCells, `SweepPhys, `SweepGrade, `SweepStage, `SweepRoute, `SweepCircuit, `SweepGrowthData, `SweepGrowthRoom, `SweepUpperBase, `SweepGrowth, `SweepUpperCount, `SweepUpperExpand, `SweepUpper, `SweepExact, `SweepProofs, `PaperReadout, `PaperCapacity, `PaperCompiler, `PaperDamage, `PaperExpansion, `PaperFinite, `PaperMoves, `PaperFreePaths, `PaperTrimming, `PaperProofs]
