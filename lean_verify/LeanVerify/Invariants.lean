import LeanVerify.Transitions
namespace LeanVerify
def anonid_gateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= anonid_gateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
