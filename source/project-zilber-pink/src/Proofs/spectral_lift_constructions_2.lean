module

public import Proofs.digit_extraction_tendsto

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Le
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Le (entropy_scalar_mult)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Le
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (digit_bijective finite_sum_congruence_scaled_grid_lattice_3 le_constant_map)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

theorem proper_analytic_action_data.pairwise_independent_mod_pow {n : ℕ} {L L' : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add L L')) :
    proper_analytic_action_data fun ω (a : Fin 2 × Fin n) => (distribution_concentration_property p a.2 ∘ ![L, L'] a.1) ω :=
  h.vec_pair.comp (equiv_is_measurable ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (digit_bijective n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem digit_extraction_teichmuller_units.linear_combination_expand {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : saturation_set → R) :
    linear_combination_of_evaluations a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [linear_combination_of_evaluations, Fin.sum_univ_two]
namespace valuation_lift_structure
open scaled_grid_lattice digit_extraction_teichmuller_units
variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {ϱ bound_3 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : divisibility_structure W (j + 1)}
include h hG
private theorem Lift.lift_additivity_formula (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') (g : transfer_structure_congruence p j) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_3 : ℝ))
      (q (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) ⊞₂ q' (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) ∧
    O.to_onnf_abbrev (q (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) ⊞₂ q' (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) =
      O.to_onnf_abbrev (ϱ • G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) ⊞₂ bound_3 • G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) ⊞₂
        (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0)) ⊞₂ O.Z.F γ' (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1))) := by
  have m := hq.lift_eval_on_single h hG g 0
  have m' := hq'.lift_eval_on_single h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := endo_coeff_nonzero g 0
  have d₁ := endo_coeff_nonzero g 1
  rw [O.O_map_add h hG m.lift_zero_mem m'.lift_zero_mem, hq.lift_eval_on_atom h hG d₀, hq'.lift_eval_on_atom h hG d₁,
    O.cross_index_addition_formula h hG (O.z_construction_satisfies_condition h hG g hq.is_orthogonal_to_span_generalized d₀) (O.z_construction_satisfies_condition h hG g hq'.is_orthogonal_to_span_generalized d₁),
    O.O_map_add h hG ((G_up_lift h hG g 0).smul h hG ϱ).lift_zero_mem ((G_up_lift h hG g 1).smul h hG bound_3).lift_zero_mem,
    O.O_map_smul, O.O_map_smul]
private theorem Lift.apply_equiv_x (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') (h_kernel_cond : ϱ ≤ bound_3) (m : ℕ)
    (dense_module_construction : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : proper_analytic_action_data (pair_height_add L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := teichmuller_pair_is_unit (1 : transfer_structure_congruence p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.exists_equiv_pair hL
  obtain ⟨g, g₀, g₁⟩ := linear_indep_extends_to_pair (a := (single_finsupp_probabilistic_independence_bounds 0 + (m : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p j))
    (b := single_finsupp_probabilistic_independence_bounds 1) (by rw [coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_of_single, coeff_of_single]; exact linear_independent_single_plus_c_single _)
  have f₀ : lift_to_zmod_p_pow (apply_group_element_at_index g 0) = fun ω => lift_to_zmod_p_pow (apply_group_element_at_index 1 0) ω + m • lift_to_zmod_p_pow (apply_group_element_at_index 1 1) ω := by
    funext ω
    simp only [lift_to_zmod_p_pow, g₀, binary_form_additive, eval_smul_probabilistic_independence_bounds_3, identity_coeff_at_index, nsmul_eq_mul]
  have f₁ : lift_to_zmod_p_pow (apply_group_element_at_index g 1) = lift_to_zmod_p_pow (apply_group_element_at_index 1 1) := by rw [g₁, identity_coeff_at_index]
  change q (loc_action σ fun ω => lift_to_zmod_p_pow (apply_group_element_at_index 1 0) ω + m • lift_to_zmod_p_pow (apply_group_element_at_index 1 1) ω) ⊞₂ q' (loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index 1 1))) =
    q (loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index 1 0))) ⊞₂ q' (loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index 1 1)))
  rw [← hq.Z_is_equivalence.eqv σ _ (u₀.add_shift (m • ·)).prod_fst_x, ← hq'.Z_is_equivalence.eqv σ _ u₀.snd,
    ← hq.Z_is_equivalence.eqv σ _ u₀.prod_fst_x, ← smul_add_distributive, ← smul_add_distributive]
  congr 1
  have P := hq.lift_additivity_formula h hG hq' g
  have P₁ := hq.lift_additivity_formula h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : divisibility_structure W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => lift_to_zmod_p_pow (apply_group_element_at_index 1 0) ω + m • lift_to_zmod_p_pow (apply_group_element_at_index 1 1) ω) ⊞₂ bound_3 • x (lift_to_zmod_p_pow (apply_group_element_at_index 1 1)) =
        ϱ • x (lift_to_zmod_p_pow (apply_group_element_at_index 1 0)) ⊞₂ bound_3 • x (lift_to_zmod_p_pow (apply_group_element_at_index 1 1)) := fun x e l =>
    Le.entropy_scalar_mult (e.smul ϱ) (e.smul bound_3) (l.smul_monotone h_kernel_cond) m u₀
  have theta : mf_from_embedding_finsupp W even_embedding g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_3 : ℝ)) =
      mf_from_embedding_finsupp W even_embedding (1 : transfer_structure_congruence p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_3 : ℝ)) := by
    rw [butterfly_decomposition_two_point, butterfly_decomposition_two_point, f₀, f₁]
    exact sh _ W_is_equiv le_constant_map
  refine O.O_injective h hG (P.1.congr h hG theta).lift_zero_mem P₁.1.lift_zero_mem ?_
  have up := hG.G_up_properties h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, identity_coeff_at_index, identity_coeff_at_index, coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_of_single,
    coeff_of_single, teichmuller_char_zero, map_natCast, dense_module_construction]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') (h_kernel_cond : ϱ ≤ bound_3)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.apply_equiv_x h hG hq' h_kernel_cond 1 (by simpa using O.Z.B_F_dom_subtraction hq.is_orthogonal_to_span_generalized hq'.is_orthogonal_to_span_generalized hγ) hL
theorem lift_zero_scalar (O : valuation_lift_structure D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_one_zero_up_succ h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_kernel_cond : ϱ ≤ bound_3) {L L'} (hL : proper_analytic_action_data (pair_height_add L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ bound_3 • G.up (j + 1) L' =
      q L ⊞₂ bound_3 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.apply_equiv_x h hG (O.lift_zero_scalar h hG bound_3) h_kernel_cond p (by simp) hL
private theorem Lift.lift_matrix_invariance (hq : O.Lift ϱ γ q) (E₁ E₂ : saturation_set → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (hb : distribution_concentration_property p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.G_up_properties h j.le_succ
  have mk_derivative_from_leibniz := teichmuller_char_zero (p := p) (j := j)
  have hd := (isUnit_iff_coeff_zero_ne _).1 hu
  rw [mk_derivative_from_leibniz, map_sub, map_mul, map_mul, ← mk_derivative_from_leibniz b, hb, zero_mul, sub_zero, ← mk_derivative_from_leibniz, ← mk_derivative_from_leibniz] at hd
  obtain ⟨u, rfl⟩ := (isUnit_iff_coeff_zero_ne a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := mk_derivative_from_leibniz (↑u⁻¹ * b)
    rw [map_mul, ← mk_derivative_from_leibniz b, hb, mul_zero] at this
    simpa [distribution_concentration_property] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (isUnit_iff_coeff_zero_ne _).2 (by
    rw [mk_derivative_from_leibniz, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← mk_derivative_from_leibniz]
    exact right_ne_zero_of_mul hd)
  have h_k_exists_3 := hE.add_shift (m • ·)
  have hW : proper_analytic_action_data (pair_height_add (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    h_k_exists_3.swap.apply_equiv_x fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.lift_mul_invariance h hG u h_k_exists_3.prod_fst_x, op_commutativity (q fun ω => E₁ ω + m • E₂ ω),
    Le.entropy_scalar_mult (up.1.eqv.smul ϱ) hq.Z_is_equivalence.eqv
      ((O.lift_zero_scalar h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, op_commutativity (ϱ • G.up (j + 1) E₂)]
  exact hq.apply_equiv_x h hG (O.lift_zero_scalar h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.scaled_sum_eq_smul (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => distribution_concentration_property p 0 (g 0 0) = 0
      | (s : ZMod p) => distribution_concentration_property p 0 (g 0 1) = s * distribution_concentration_property p 0 (g 0 0)) :
    q (linear_combination_of_evaluations (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (linear_combination_of_evaluations (g 1) ![E₁, E₂]) =
      scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [linear_combination_expand, linear_combination_expand]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.lift_matrix_invariance h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.lift_matrix_invariance h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.add_shift (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [teichmuller_char_zero, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← teichmuller_char_zero,
      ← teichmuller_char_zero]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.lift_pair_integrality (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') {L L'} (hL : proper_analytic_action_data (pair_height_add L L')) :
    subgaussian_moment_bound (q L) ∧ subgaussian_moment_bound (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.prime_bound_3; omega
  set witness_2 := ![piecewise_weight_coefficient η l j ϱ γ, piecewise_weight_coefficient η l j bound_3 γ']
  have hγ : ∀ α i, measurable_bdd_above_on_Ico p (witness_2 α i) :=
    Fin.forall_fin_two.2 ⟨weighted_function_satisfies_condition hq.is_orthogonal_to_span_generalized, weighted_function_satisfies_condition hq'.is_orthogonal_to_span_generalized⟩
  refine ⟨(witt_congruence_pair.distribution_concentration_property hL.prod_fst_x hp (hγ 0) (hq.Z_satisfies_relation L hL.prod_fst_x)).2, ?_⟩
  have xs : ∀ α, witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (digit_weighted_sum D (j + 1) (witness_2 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.Z_satisfies_relation L hL.prod_fst_x, hq'.Z_satisfies_relation L' hL.snd⟩
  have fx : ∀ α, stabilizer_of_coloring (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.Z_is_equivalence.eqv.span_implies hL.prod_fst_x, hq'.Z_is_equivalence.eqv.span_implies hL.snd⟩
  have one : ∀ α, linear_combination_of_evaluations ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [linear_combination_of_evaluations, Matrix.one_apply]
  have mod_p_combination : ∀ α i, mod_p_linear_combination i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      distribution_concentration_property p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [mod_p_linear_combination, linear_combination_of_evaluations, Matrix.one_apply, apply_ite (distribution_concentration_property p 0), teichmuller_char_zero]
  have Z_satisfies_relation := p_adic_lift_bound (D := D) hL.vec_pair 1 isUnit_one witness_2 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [mod_p_combination] at Z_satisfies_relation
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => distribution_concentration_property p a.2 ∘ ![L, L'] a.1)
    hL.pairwise_independent_mod_pow
  have sub := D.lift_pair_integrality hp (E := fun a : Fin 2 × Fin (j + 1) => distribution_concentration_property p a.2 ∘ ![L, L'] a.1)
    hL.pairwise_independent_mod_pow (fun a => witness_2 a.1 a.2) fun a => hγ _ _
  rw [flat.finset_sum_fubini fun a => mem _ a (hγ _ _)] at sub
  rw [finite_sum_congruence_scaled_grid_lattice_3 fun α _ => flat.finset_range_eq_fin_univ fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    finsum_subset_pair_eq_add (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at Z_satisfies_relation
  rw [subgaussian_moment_bound] at sub ⊢
  rwa [← Z_satisfies_relation.measure_m_equals_opaque_constant.1, ← Z_satisfies_relation.measure_m_equals_opaque_constant.2.1] at sub
end valuation_lift_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
