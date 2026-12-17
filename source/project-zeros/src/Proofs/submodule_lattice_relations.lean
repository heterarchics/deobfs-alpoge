module
public import Proofs.measure_preserving_embedding
public import Proofs.subobject_valuation_galois

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section section_start_11
variable {R : Type} [CommRing R] {M : distance_structure_entropy_decomposition_determinant.{0} R} {ι : Type} [Fintype ι]

theorem rel_sup_right_eq_field_valuation_galois (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] using h

theorem rel_mono_left_field_valuation_galois {A A' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : A ≤ A') (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.rel_triangle_ineq A A' B
    _ = M.rel A' B := by rw [M.rel_zero_of_le h, zero_add]

theorem rel_anti_right_field_valuation_galois (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.rel_triangle_ineq A B B'
    _ = M.rel A B := by rw [M.rel_zero_of_le h, add_zero]

theorem rel_sup_left_subadditive (A A' B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← rel_sup_right_eq_field_valuation_galois (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    rel_sup_right_eq_field_valuation_galois, rel_sup_right_eq_field_valuation_galois]
  exact add_le_add (rel_anti_right_field_valuation_galois A le_sup_right) le_rfl

theorem rel_inf_right_subadditive (A B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.rel_inf_eq_rel A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.rel_triangle_ineq _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.rel_inf_eq_rel, ← inf_assoc, M.rel_inf_eq_rel]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (rel_mono_left_field_valuation_galois inf_le_left B')

theorem rel_sup_left_absorb (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← rel_sup_right_eq_field_valuation_galois (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, rel_sup_right_eq_field_valuation_galois]

end section_start_11

theorem modular_law_sub {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier]
  exact sup_inf_assoc_of_le _ (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h)

section Stable
variable (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem closed_under_sup_field_valuation_galois {S S' : T.Sub (κ × D)} (h : stable_under_scalars T ω S) (h' : stable_under_scalars T ω S') :
    stable_under_scalars T ω (S ⊔ S') := fun a => by
  unfold scalar_matrix_subobject_map subobject_map_matrix at *
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  exact sup_le_sup (h a) (h' a)

theorem closed_under_inf_field_valuation_galois {S S' : T.Sub (κ × D)} (h : stable_under_scalars T ω S) (h' : stable_under_scalars T ω S') :
    stable_under_scalars T ω (S ⊓ S') := fun a => by
  unfold scalar_matrix_subobject_map subobject_map_matrix at *
  exact le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans (h a)) ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (h' a))

theorem closed_under_bot : stable_under_scalars T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold scalar_matrix_subobject_map subobject_map_matrix; rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]

end Stable

namespace measure_preserving_embedding_structure
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} (p_ne_o : measure_preserving_embedding_structure T ω f) {κ : Type} [Fintype κ]

theorem J_maps_into_closed [DecidableEq κ] (A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : stable_under_scalars T ω (p_ne_o.J κ A) :=
  (p_ne_o.field_reduction_3 (p_ne_o.J κ A)).1 ⟨A, rfl⟩

theorem closed_is_in_image_of_J [DecidableEq κ] {S : T.Sub (κ × D)} (h : stable_under_scalars T ω S) : ∃ A, p_ne_o.J κ A = S :=
  (p_ne_o.field_reduction_3 S).2 h

theorem embedding_preserves_sup (A B : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : p_ne_o.J κ (A ⊔ B) = p_ne_o.J κ A ⊔ p_ne_o.J κ B := by
  classical
  obtain ⟨X, hX⟩ := p_ne_o.closed_is_in_image_of_J (closed_under_sup_field_valuation_galois T ω (p_ne_o.J_maps_into_closed A) (p_ne_o.J_maps_into_closed B))
  apply le_antisymm
  · rw [← hX]
    refine (p_ne_o.J κ).le_iff_le.2 (sup_le ((p_ne_o.J κ).le_iff_le.1 ?_) ((p_ne_o.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((p_ne_o.J κ).monotone le_sup_left) ((p_ne_o.J κ).monotone le_sup_right)

theorem embedding_preserves_inf (A B : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : p_ne_o.J κ (A ⊓ B) = p_ne_o.J κ A ⊓ p_ne_o.J κ B := by
  classical
  obtain ⟨X, hX⟩ := p_ne_o.closed_is_in_image_of_J (closed_under_inf_field_valuation_galois T ω (p_ne_o.J_maps_into_closed A) (p_ne_o.J_maps_into_closed B))
  apply le_antisymm
  · exact le_inf ((p_ne_o.J κ).monotone inf_le_left) ((p_ne_o.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (p_ne_o.J κ).le_iff_le.2 (le_inf ((p_ne_o.J κ).le_iff_le.1 ?_) ((p_ne_o.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem jacobian_preserves_bottom : p_ne_o.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := p_ne_o.closed_is_in_image_of_J (closed_under_bot T ω (κ := κ))
  exact le_antisymm (((p_ne_o.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def J_inverse_jacobian_operator (S : T.Sub (κ × D)) : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ := if h : ∃ A, p_ne_o.J κ A = S then h.choose else ⊥

theorem j_k_involutive_on_range [DecidableEq κ] {S : T.Sub (κ × D)} (h : stable_under_scalars T ω S) : p_ne_o.J κ (p_ne_o.J_inverse_jacobian_operator S) = S := by
  have h' := p_ne_o.closed_is_in_image_of_J h
  unfold J_inverse_jacobian_operator
  rw [dif_pos h']
  exact h'.choose_spec

theorem rel_scaled_via_approx (hf : 0 < f) (A B : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    p_ne_o.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (p_ne_o.J κ A) (p_ne_o.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [p_ne_o.rel_scaling, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem q_rel_finite_iff_t_rel_finite (hf : 0 < f) (A B : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    p_ne_o.Q.rel A B ≠ ∞ ↔ T.rel (p_ne_o.J κ A) (p_ne_o.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [p_ne_o.rel_scaling]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem ultraproduct_rel_tendsto {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ)
    (h : Tendsto (fun a => T.rel (p_ne_o.J κ (A a)) (p_ne_o.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => p_ne_o.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [p_ne_o.rel_scaled_via_approx hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end measure_preserving_embedding_structure

end additive_combinatorics_sieve.Field
