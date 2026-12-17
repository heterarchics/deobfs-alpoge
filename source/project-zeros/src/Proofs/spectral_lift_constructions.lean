module

public import Proofs.digit_extraction_convergence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

theorem uniform_random_variable.pairwise_independent_mod_pow {n : ℕ} {L L' : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair L L')) :
    uniform_random_variable fun ω (a : Fin 2 × Fin n) => (tensor_decomposition_constrained p a.2 ∘ ![L, L'] a.1) ω :=
  h.vec_pair.comp (equiv_is_valid ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (digit_bijective n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem digit_extraction_teichmuller_units.linear_combination_expand {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : product_finite_type → R) :
    integral_step_def a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [integral_step_def, Fin.sum_univ_two]
namespace valuation_lift_structure
open scaled_grid_lattice digit_extraction_teichmuller_units
variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {ϱ bound_2 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : modular_function_space W (j + 1)}
include h hG
private theorem Lift.span_abbrev (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') (g : transfer_structure_congruence p j) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_2 : ℝ))
      (q (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) ⊞₂ q' (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1))) ∧
    O.to_onnf_abbrev (q (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) ⊞₂ q' (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1))) =
      O.to_onnf_abbrev (ϱ • G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) ⊞₂ bound_2 • G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1))) ⊞₂
        (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 0)) ⊞₂ O.Z.F γ' (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 1))) := by
  have m := hq.lift_eval_on_single h hG g 0
  have m' := hq'.lift_eval_on_single h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := endo_coeff_nonzero g 0
  have d₁ := endo_coeff_nonzero g 1
  rw [O.O_map_add h hG m.above_mem_C m'.above_mem_C, hq.lift_eval_on_atom h hG d₀, hq'.lift_eval_on_atom h hG d₁,
    O.cross_index_addition_formula h hG (O.z_construction_satisfies_condition h hG g hq.weighted_step_function d₀) (O.z_construction_satisfies_condition h hG g hq'.weighted_step_function d₁),
    O.O_map_add h hG ((G_up_lift h hG g 0).smul h hG ϱ).above_mem_C ((G_up_lift h hG g 1).smul h hG bound_2).above_mem_C,
    O.O_map_smul, O.O_map_smul]
private theorem Lift.rel_update (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') (h_kernel_cond : ϱ ≤ bound_2) (m : ℕ)
    (nonempty_of_covering_data : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : uniform_random_variable (shifted_pair L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := teichmuller_pair_is_unit (1 : transfer_structure_congruence p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.conj_pair_local hL
  obtain ⟨g, g₀, g₁⟩ := linear_indep_extends_to_pair (a := (single_finsupp_probabilistic_independence_bounds 0 + (m : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p j))
    (b := single_finsupp_probabilistic_independence_bounds 1) (by rw [coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_of_single, coeff_of_single]; exact linear_independent_single_plus_c_single _)
  have f₀ : lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) = fun ω => lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 0) ω + m • lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1) ω := by
    funext ω
    simp only [lift_to_zmod_p_pow, g₀, binary_form_additive, eval_smul_probabilistic_independence_bounds_3, identity_coeff_at_index, nsmul_eq_mul]
  have f₁ : lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) = lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1) := by rw [g₁, identity_coeff_at_index]
  change q (loc_action σ fun ω => lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 0) ω + m • lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1) ω) ⊞₂ q' (loc_action σ (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1))) =
    q (loc_action σ (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 0))) ⊞₂ q' (loc_action σ (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1)))
  rw [← hq.output_satisfies.eqv σ _ (u₀.add_shift (m • ·)).fst_2, ← hq'.output_satisfies.eqv σ _ u₀.snd,
    ← hq.output_satisfies.eqv σ _ u₀.fst_2, ← smul_add_distributive, ← smul_add_distributive]
  congr 1
  have P := hq.span_abbrev h hG hq' g
  have P₁ := hq.span_abbrev h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : modular_function_space W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 0) ω + m • lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1) ω) ⊞₂ bound_2 • x (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1)) =
        ϱ • x (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 0)) ⊞₂ bound_2 • x (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 1)) := fun x e l =>
    Le.entropy_scalar_mult (e.smul ϱ) (e.smul bound_2) (l.smul_monotone h_kernel_cond) m u₀
  have theta : V_sum W even_embedding g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_2 : ℝ)) =
      V_sum W even_embedding (1 : transfer_structure_congruence p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (bound_2 : ℝ)) := by
    rw [butterfly_decomposition_two_point, butterfly_decomposition_two_point, f₀, f₁]
    exact sh _ W_is_equiv le_constant_map
  refine O.O_injective h hG (P.1.congr h hG theta).above_mem_C P₁.1.above_mem_C ?_
  have up := hG.G_up_properties h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, identity_coeff_at_index, identity_coeff_at_index, coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_of_single,
    coeff_of_single, reduction_mod_p, map_natCast, nonempty_of_covering_data]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') (h_kernel_cond : ϱ ≤ bound_2)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.rel_update h hG hq' h_kernel_cond 1 (by simpa using O.Z.flat_bounded_by_n hq.weighted_step_function hq'.weighted_step_function hγ) hL
theorem lift_zero_scalar (O : valuation_lift_structure D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_one_zero_up_succ h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_kernel_cond : ϱ ≤ bound_2) {L L'} (hL : uniform_random_variable (shifted_pair L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ bound_2 • G.up (j + 1) L' =
      q L ⊞₂ bound_2 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.rel_update h hG (O.lift_zero_scalar h hG bound_2) h_kernel_cond p (by simp) hL
private theorem Lift.stab_u_alpha (hq : O.Lift ϱ γ q) (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (hb : tensor_decomposition_constrained p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.G_up_properties h j.le_succ
  have decode_integer_from_nat := reduction_mod_p (p := p) (j := j)
  have hd := (isUnit_iff_coeff_zero_ne _).1 hu
  rw [decode_integer_from_nat, map_sub, map_mul, map_mul, ← decode_integer_from_nat b, hb, zero_mul, sub_zero, ← decode_integer_from_nat, ← decode_integer_from_nat] at hd
  obtain ⟨u, rfl⟩ := (isUnit_iff_coeff_zero_ne a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := decode_integer_from_nat (↑u⁻¹ * b)
    rw [map_mul, ← decode_integer_from_nat b, hb, mul_zero] at this
    simpa [tensor_decomposition_constrained] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (isUnit_iff_coeff_zero_ne _).2 (by
    rw [decode_integer_from_nat, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← decode_integer_from_nat]
    exact right_ne_zero_of_mul hd)
  have h_k_exists_2 := hE.add_shift (m • ·)
  have hW : uniform_random_variable (shifted_pair (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    h_k_exists_2.swap.rel_update fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.stdBasis_x h hG u h_k_exists_2.fst_2, op_commutativity (q fun ω => E₁ ω + m • E₂ ω),
    Le.entropy_scalar_mult (up.1.eqv.smul ϱ) hq.output_satisfies.eqv
      ((O.lift_zero_scalar h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, op_commutativity (ϱ • G.up (j + 1) E₂)]
  exact hq.rel_update h hG (O.lift_zero_scalar h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.scaled_sum_eq_smul (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => tensor_decomposition_constrained p 0 (g 0 0) = 0
      | (s : ZMod p) => tensor_decomposition_constrained p 0 (g 0 1) = s * tensor_decomposition_constrained p 0 (g 0 0)) :
    q (integral_step_def (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (integral_step_def (g 1) ![E₁, E₂]) =
      approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [linear_combination_expand, linear_combination_expand]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.stab_u_alpha h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.stab_u_alpha h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.add_shift (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [reduction_mod_p, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← reduction_mod_p,
      ← reduction_mod_p]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.lift_pair_integrality (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') {L L'} (hL : uniform_random_variable (shifted_pair L L')) :
    subgaussian_moment_bound (q L) ∧ subgaussian_moment_bound (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.prime_bound_2; omega
  set witness_2 := ![piecewise_weight_coefficient η l j ϱ γ, piecewise_weight_coefficient η l j bound_2 γ']
  have hγ : ∀ α i, measurable_bdd_above_on_Ico p (witness_2 α i) :=
    Fin.forall_fin_two.2 ⟨weighted_function_satisfies_condition hq.weighted_step_function, weighted_function_satisfies_condition hq'.weighted_step_function⟩
  refine ⟨(corner_distance_structure.tensor_decomposition_constrained hL.fst_2 hp (hγ 0) (hq.Z_satisfies_relation L hL.fst_2)).2, ?_⟩
  have xs : ∀ α, corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (digit_weighted_sum D (j + 1) (witness_2 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.Z_satisfies_relation L hL.fst_2, hq'.Z_satisfies_relation L' hL.snd⟩
  have fx : ∀ α, stabilizer_of_coloring (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.output_satisfies.eqv.span_implies hL.fst_2, hq'.output_satisfies.eqv.span_implies hL.snd⟩
  have one : ∀ α, integral_step_def ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [integral_step_def, Matrix.one_apply]
  have mod_p_combination : ∀ α i, mod_p_linear_combination i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      tensor_decomposition_constrained p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [mod_p_linear_combination, integral_step_def, Matrix.one_apply, apply_ite (tensor_decomposition_constrained p 0), reduction_mod_p]
  have Z_satisfies_relation := p_adic_lift_bound (D := D) hL.vec_pair 1 isUnit_one witness_2 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [mod_p_combination] at Z_satisfies_relation
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => tensor_decomposition_constrained p a.2 ∘ ![L, L'] a.1)
    hL.pairwise_independent_mod_pow
  have sub := D.lift_pair_integrality hp (E := fun a : Fin 2 × Fin (j + 1) => tensor_decomposition_constrained p a.2 ∘ ![L, L'] a.1)
    hL.pairwise_independent_mod_pow (fun a => witness_2 a.1 a.2) fun a => hγ _ _
  rw [flat.finset_sum_fubini fun a => mem _ a (hγ _ _)] at sub
  rw [finset_sum_congr_modular_pair_constructions fun α _ => flat.finset_range_eq_fin_univ fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    finsum_subset_pair_eq_add (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at Z_satisfies_relation
  rw [subgaussian_moment_bound] at sub ⊢
  rwa [← Z_satisfies_relation.pushforward_measure.1, ← Z_satisfies_relation.pushforward_measure.2.1] at sub
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
