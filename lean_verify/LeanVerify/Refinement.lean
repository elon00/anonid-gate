import LeanVerify.Correctness
namespace LeanVerify
def anonid_gateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (anonid_gateMint anonid_gateInit 2 (2 * anonid_gateUnitCostWei)).isSome = true := by decide
example : anonid_gateMint { anonid_gateInit with locked := 2 } 1 anonid_gateUnitCostWei = none := by decide
example : anonid_gateAcceptOwner anonid_gateInit 0 = none := by decide
end LeanVerify
