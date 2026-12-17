module
public import Proofs.sup_submodule_operator

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem submodule_map_decomposition {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.preimage_2 s = (A ⊓ (⊥ : M.Sub ι).preimage_2 (1 - s * t)).map t := by
  ext y
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_of_matrix_submodule, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨base_tag_true M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [matrix_vec_mul_sub, matrix_vec_mul_one, ← matrix_to_linear_map_mul_apply, matrix_to_linear_map_mul_apply t s, h, matrix_vec_mul_one, sub_self]
    · rw [matrix_to_linear_map_mul_apply, h, matrix_vec_mul_one]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [matrix_vec_mul_sub, matrix_vec_mul_one, sub_eq_zero] at hx0
    rw [matrix_to_linear_map_mul_apply, ← hx0]
    exact hx

theorem field_structure_field_valuation_galois.rel_finite_under_B {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} (B : field_structure_field_valuation_galois T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.tendsto_to_zero_transverse_tendsto X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, phi_bound⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.power_2 (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := ring_like_structure_on_relation.rel_scaled_by_t φ (T.power_in_span_2 (-φ) _ (B.u_is_closed (κ := κ))) (B.u_is_closed (κ := κ))
    rw [← ring_like_structure_on_relation.add_apply_2 _ _ B.u_is_closed, add_neg_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity B.u_is_closed] at e
    rw [← e, (B.pure κ).rel_scaled_by_t phi_bound]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.rel_triangle_ineq _ _ _)

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} (p_ne_o : measure_preserving_embedding_structure T ω f) (B : field_structure_field_valuation_galois T ω f)

def admissible_sublattice (κ : Type) [Fintype κ] : Sublattice (p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) where
  carrier := {A | p_ne_o.J κ A ∈ T.C (κ × D) ∧ B.tendsto_to_zero_transverse_tendsto (p_ne_o.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [p_ne_o.embedding_preserves_sup]
    exacts [(T.C _).sup_mem hA.1 hA'.1, field_structure_field_valuation_galois.tendsto_to_zero_transverse_tendsto.sup_2 B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [p_ne_o.embedding_preserves_inf]
    exacts [(T.C _).inf_mem hA.1 hA'.1, field_structure_field_valuation_galois.tendsto_to_zero_transverse_tendsto.mono B hA.2 inf_le_left]

def finite_rel_sublattice (κ : Type) [Fintype κ] : Sublattice (p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) where
  carrier := {A | A ∈ admissible_sublattice p_ne_o B κ ∧ T.rel (B.u κ) (p_ne_o.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(admissible_sublattice p_ne_o B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [p_ne_o.embedding_preserves_sup]
    exact ne_top_of_le_ne_top hA.2 (rel_anti_right_field_valuation_galois _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(admissible_sublattice p_ne_o B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [p_ne_o.embedding_preserves_inf]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (rel_inf_right_subadditive _ _ _)

def scale_submodule (r : ℝ) {κ : Type} [Fintype κ] (A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ := p_ne_o.J_inverse_jacobian_operator (T.power_2 r (p_ne_o.J κ A))

variable {p_ne_o B}

theorem scale_J_commutes {κ : Type} [Fintype κ] {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ admissible_sublattice p_ne_o B κ) (r : ℝ) :
    p_ne_o.J κ (scale_submodule p_ne_o r A) = T.power_2 r (p_ne_o.J κ A) := by
  classical
  exact p_ne_o.j_k_involutive_on_range (smul_preserved hA.1 (p_ne_o.J_maps_into_closed A) r)

theorem scale_preserves_admissible {κ : Type} [Fintype κ] {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ admissible_sublattice p_ne_o B κ) (r : ℝ) :
    scale_submodule p_ne_o r A ∈ admissible_sublattice p_ne_o B κ := by
  refine ⟨?_, ?_⟩ <;> rw [scale_J_commutes hA]
  exacts [T.power_in_span_2 _ _ hA.1, field_structure_field_valuation_galois.tendsto_to_zero_transverse_tendsto.power_2 B hA.1 hA.2 r]

theorem pow_in_admissible (κ : Type) [Fintype κ] : (p_ne_o.unit_submodule_from_B B).pow κ ∈ admissible_sublattice p_ne_o B κ := by
  refine ⟨?_, ?_⟩ <;> rw [p_ne_o.J_pow_eq_Bu]
  exacts [B.u_is_closed, field_structure_field_valuation_galois.u_is_transverse B]

theorem pow_in_finite_rel (κ : Type) [Fintype κ] : (p_ne_o.unit_submodule_from_B B).pow κ ∈ finite_rel_sublattice p_ne_o B κ :=
  ⟨pow_in_admissible κ, by rw [p_ne_o.J_pow_eq_Bu, T.rel_zero_of_le le_rfl]; exact ENNReal.zero_ne_top⟩

theorem scale_pow_equals_u (κ : Type) [Fintype κ] (r : ℝ) :
    p_ne_o.J κ (scale_submodule p_ne_o r ((p_ne_o.unit_submodule_from_B B).pow κ)) = T.power_2 r (B.u κ) := by
  rw [scale_J_commutes (pow_in_admissible κ), p_ne_o.J_pow_eq_Bu]

end jacobian_semimodule_scaling

end additive_combinatorics_sieve.Field
