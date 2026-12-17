module
public import Proofs.galois_submodule_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem quotient_map_yields_positive (x : h.W.M.F) : global_stabilizer (proj_onto_set x) :=
  (projection_properties_probabilistic_independence_bounds_3 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2 x).1

theorem quotient_map_preserves_seminorm_on_positive (x p : h.W.M.F) (hp : global_stabilizer p) : fin_sum_inclusion x p = fin_sum_inclusion (proj_onto_set x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.existence_of_dual_element p hp
  have hc := projection_properties_probabilistic_independence_bounds_3 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2 x
  have h1 : fin_sum_inclusion x p ≤ fin_sum_inclusion (proj_onto_set x) p := hc.2.2.1 p hp
  have h2 : fin_sum_inclusion x p' ≤ fin_sum_inclusion (proj_onto_set x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (proj_onto_set x)
  linarith

theorem zero_iff_projection_zero (x : h.W.M.F) : is_nonpositive_on_special_set x ↔ ∀ p : h.W.M.F, global_stabilizer p → fin_sum_inclusion x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.existence_of_dual_element p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem norm_add_nonneg_smul : IsClosed {x : h.W.M.F | is_nonpositive_on_special_set x} ∧ (∀ x y : h.W.M.F, is_nonpositive_on_special_set x → is_nonpositive_on_special_set y → is_nonpositive_on_special_set (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), is_nonpositive_on_special_set x → is_nonpositive_on_special_set (c • x) := by
  refine ⟨zero_projection_set_is_closed, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.bilinear_additivity_and_isometry p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem quotient_map_injective_on_seminorm (z q : h.W.M.F) (hq : global_stabilizer q) (e : ∀ u : h.W.M.F, global_stabilizer u → fin_sum_inclusion z u = fin_sum_inclusion q u) :
    proj_onto_set z = q := by
  have h1 : proj_onto_set z = proj_onto_set q := projection_depends_only_on_inner_products (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2 e
  rw [h1]
  exact katet_metric_space.proj_of_mem_eq_self ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2) hq

theorem quotient_map_is_additive_and_homogeneous (x y : h.W.M.F) (c : ℝ≥0) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    global_stabilizer (proj_onto_set x) ∧ proj_onto_set (x ⊞₂ y) = proj_onto_set x ⊞₂ proj_onto_set y ∧ proj_onto_set (c • x) = c • proj_onto_set x ∧ proj_onto_set (g • x) = proj_onto_set x := by
  refine ⟨h.quotient_map_yields_positive x, ?_, ?_, (projection_idempotent_invariant g x).1⟩
  · apply h.quotient_map_injective_on_seminorm
    · exact (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.box _ (h.quotient_map_yields_positive x) _ (h.quotient_map_yields_positive y)
    · intro u hu
      rw [(h.bilinear_additivity_and_isometry u hu x y).1, (h.bilinear_additivity_and_isometry u hu (proj_onto_set x) (proj_onto_set y)).1, ← h.quotient_map_preserves_seminorm_on_positive x u hu,
        ← h.quotient_map_preserves_seminorm_on_positive y u hu]
  · apply h.quotient_map_injective_on_seminorm
    · exact (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.smul c _ (h.quotient_map_yields_positive x)
    · intro u hu
      rw [inner_smul_left_nnreal, inner_smul_left_nnreal, ← h.quotient_map_preserves_seminorm_on_positive x u hu]

def real_cast_bound_at_level (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.existence_of_dual_element (proj_onto_set x) (h.quotient_map_is_additive_and_homogeneous x x 0 1).1).choose

theorem exists_complement_with_vanishing_seminorm (x : h.W.M.F) : ∃ p' : h.W.M.F, global_stabilizer p' ∧ proj_onto_set x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, fin_sum_inclusion y (proj_onto_set x) + fin_sum_inclusion y p' = 0) ∧ h.real_cast_bound_at_level x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.existence_of_dual_element (proj_onto_set x) (h.quotient_map_is_additive_and_homogeneous x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem choice_is_well_defined {a b : h.W.M.F} (ha : global_stabilizer a) (hb : global_stabilizer b) (e : a = b) :
    (h.existence_of_dual_element a ha).choose = (h.existence_of_dual_element b hb).choose := by
  subst e
  rfl

theorem norm_add_linear (q : h.W.M.F) (hq : global_stabilizer q) (z n : h.W.M.F) :
    fin_sum_inclusion z (n ⊞₂ q) = fin_sum_inclusion z n + fin_sum_inclusion z q := by
  obtain ⟨q', -, h_le_two_s_minus_t, hsum⟩ := h.existence_of_dual_element q hq
  have sum_eq_zero_2 : q ⊞₂ q' = 0 := h_le_two_s_minus_t
  exact valid_params_probabilistic_independence_bounds.additive_pairing sum_eq_zero_2 (hsum n) (hsum z)

theorem norm_pair_decomposition (n n' q q' : h.W.M.F) (hn : is_nonpositive_on_special_set n) (hn' : is_nonpositive_on_special_set n') (hq : global_stabilizer q) (hq' : global_stabilizer q') :
    fin_sum_inclusion (n ⊞₂ q) (n' ⊞₂ q') = fin_sum_inclusion n n' + fin_sum_inclusion q q' := by
  rw [h.norm_add_linear q' hq', (h.bilinear_additivity_and_isometry q' hq' n q).1, (h.zero_iff_projection_zero n).1 hn q' hq', hermitian_trace_form_symmetric (n ⊞₂ q) n',
    h.norm_add_linear q hq, (h.zero_iff_projection_zero n').1 hn' q hq, hermitian_trace_form_symmetric n' n]
  ring

theorem dist_squared_pythagorean (n n' q q' : h.W.M.F) (hn : is_nonpositive_on_special_set n) (hn' : is_nonpositive_on_special_set n') (hq : global_stabilizer q) (hq' : global_stabilizer q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := dist_sq_expansion_normed_cone_structure (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := dist_sq_expansion_normed_cone_structure n n'
  have g_inverse_lipschitz := dist_sq_expansion_normed_cone_structure q q'
  have s1 := h.norm_pair_decomposition n n' q q' hn hn' hq hq'
  have s2 := h.norm_pair_decomposition n n q q hn hn hq hq
  have cancellation_mod_three := h.norm_pair_decomposition n' n' q' q' hn' hn' hq' hq'
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at s2 cancellation_mod_three
  linarith

theorem dist_nilpotent_offset (n q : h.W.M.F) (hn : is_nonpositive_on_special_set n) (hq : global_stabilizer q) : dist n (n ⊞₂ q) = p_adic_norm_formula q := by
  have e := h.dist_squared_pythagorean n n 0 q hn hn (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.zero hq
  rw [op_zero_right, dist_self] at e
  have zero_character_bounded_denominator : 0 ≤ p_adic_norm_formula q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = p_adic_norm_formula q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem orthogonal_decomposition_properties_field_ext_galois_submodule (x : h.W.M.F) : is_nonpositive_on_special_set (h.real_cast_bound_at_level x) ∧ x = h.real_cast_bound_at_level x ⊞₂ proj_onto_set x ∧ dist (h.real_cast_bound_at_level x) x = p_adic_norm_formula (proj_onto_set x) := by
  obtain ⟨p', hp', h_le_two_s_minus_t, hsum, hrc⟩ := h.exists_complement_with_vanishing_seminorm x
  have hn : is_nonpositive_on_special_set (h.real_cast_bound_at_level x) := by
    intro p hp
    have e : fin_sum_inclusion (h.real_cast_bound_at_level x) p = 0 := by
      rw [hrc, (h.bilinear_additivity_and_isometry p hp x p').1, h.quotient_map_preserves_seminorm_on_positive x p hp, ← (h.bilinear_additivity_and_isometry p hp (proj_onto_set x) p').1, h_le_two_s_minus_t,
        zero_cone_shift_subtraction_properties]
    exact e.le
  have hx : x = h.real_cast_bound_at_level x ⊞₂ proj_onto_set x := by
    have base_result_concludes_main_package : p' ⊞₂ proj_onto_set x = 0 := by rw [op_commutativity]; exact h_le_two_s_minus_t
    have embed_extended_into_augmented : valid_params_probabilistic_independence_bounds p' (proj_onto_set x) x := by
      show fin_sum_inclusion x p' + fin_sum_inclusion x (proj_onto_set x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (valid_params_probabilistic_independence_bounds.of_stab base_result_concludes_main_package embed_extended_into_augmented).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.dist_nilpotent_offset (h.real_cast_bound_at_level x) (proj_onto_set x) hn (h.quotient_map_yields_positive x)
  rw [← hx] at e
  exact e

theorem projection_preserves_membership (x : h.W.M.F) (I : Finset pair_index_type_entropy_decomposition_determinant) {Γ : Type} (Z : saturation_set → Γ) :
    (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x → renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (h.real_cast_bound_at_level x)) ∧ (stabilizer_of_coloring Z x → stabilizer_of_coloring Z (h.real_cast_bound_at_level x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.exists_complement_with_vanishing_seminorm x
  constructor
  · intro hl g I' hg hd
    rw [hrc, smul_add_distributive, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, smul_add_distributive, hf g hg, hp' g]

theorem projection_equivariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : h.real_cast_bound_at_level (g • x) = g • h.real_cast_bound_at_level x := by
  have hc := h.choice_is_well_defined (h.quotient_map_is_additive_and_homogeneous (g • x) (g • x) 0 1).1 (h.quotient_map_is_additive_and_homogeneous x x 0 1).1 (projection_idempotent_invariant g x).1
  have hinv : global_stabilizer (h.existence_of_dual_element (proj_onto_set x) (h.quotient_map_is_additive_and_homogeneous x x 0 1).1).choose :=
    (h.existence_of_dual_element (proj_onto_set x) (h.quotient_map_is_additive_and_homogeneous x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.existence_of_dual_element (proj_onto_set (g • x)) (h.quotient_map_is_additive_and_homogeneous (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.existence_of_dual_element (proj_onto_set x) (h.quotient_map_is_additive_and_homogeneous x x 0 1).1).choose)
  rw [hc, smul_add_distributive, hinv g]

theorem projection_contractive_field_ext_galois_submodule (x y : h.W.M.F) : dist (h.real_cast_bound_at_level x) (h.real_cast_bound_at_level y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.orthogonal_decomposition_properties_field_ext_galois_submodule x
  obtain ⟨hny, hy, -⟩ := h.orthogonal_decomposition_properties_field_ext_galois_submodule y
  have e := h.dist_squared_pythagorean (h.real_cast_bound_at_level x) (h.real_cast_bound_at_level y) (proj_onto_set x) (proj_onto_set y) hnx hny (h.quotient_map_yields_positive x)
    (h.quotient_map_yields_positive y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.real_cast_bound_at_level x) (y := h.real_cast_bound_at_level y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (proj_onto_set x) (proj_onto_set y))]

theorem projection_fixes_nilpotent (x : h.W.M.F) (hx : is_nonpositive_on_special_set x) : h.real_cast_bound_at_level x = x := by
  have h0 : proj_onto_set x = 0 := (entropy_decomposition_determinant.probabilistic_independence_bounds.zero_iff_projection_zero x).1 hx
  have e := (h.orthogonal_decomposition_properties_field_ext_galois_submodule x).2.1
  rw [h0, op_zero_right] at e
  exact e.symm

end Ext

end additive_combinatorics_sieve.Field
