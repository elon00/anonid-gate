import LeanVerify.Invariants
namespace LeanVerify
theorem anonid_gate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : anonid_gateMint st amt val = none := by
  simp [anonid_gateMint, hLock]

theorem anonid_gate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * anonid_gateUnitCostWei) : anonid_gateMint st amt val = none := by
  unfold anonid_gateMint
  simp [Nat.not_le_of_lt hUnder]

theorem anonid_gate_zero_owner_rejected (st : ContractState) :
    anonid_gateAcceptOwner st 0 = none := by
  simp [anonid_gateAcceptOwner]
end LeanVerify
