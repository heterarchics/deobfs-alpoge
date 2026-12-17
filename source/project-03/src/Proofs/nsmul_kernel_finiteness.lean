import Proofs.finite_set_fixes_point
import Proofs.nsmul_kernel_cardinality

namespace kz_exponential_property.lie_adjugation_intertwining

open NumberField galois_stabilizer_arithmetic
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic}

theorem nsmul_hom_kernel_is_finite (h : nsmul_surjective_kernel_card) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem finite_set_fixed_point_via_finset {X : proper_integral_group_object_galois_stabilizer_arithmetic K} {s : Set (main_structure_unitary_approximation_setup X)} (hs : s.Finite) :
    ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : main_structure_unitary_approximation_setup X => finite_set_fixes_point_proof P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end kz_exponential_property.lie_adjugation_intertwining
