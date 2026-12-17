import Proofs.quadratic_form_tendsto

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace analytic_transfer_linearity
variable {n : ℕ}

theorem fderiv_comp_T_n {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem analytic_add_smul {g g' : E n → sq_matrix n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : local_smooth_frame_condition g θ y₀) (q : local_smooth_frame_condition g' θ' y₀) :
    local_smooth_frame_condition (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold local_smooth_frame_condition at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => fderiv_comp_T_n a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := q.2 j k
  unfold power_basis_from_adjoin at p1 field_extension_valuation_closure ⊢
  unfold primrec_list_int_get at p2 existence_of_t_and_pi ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 field_extension_valuation_closure existence_of_t_and_pi ⊢
  exact ⟨by linear_combination p1 + a * field_extension_valuation_closure, by linear_combination p2 + a * existence_of_t_and_pi⟩

theorem analytic_zero_analytic_transfer_linearity (y₀ : E n) : local_smooth_frame_condition (fun _ => (0 : sq_matrix n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [power_basis_from_adjoin, primrec_list_int_get]⟩

theorem integral_add_smul {Z : compact_riemannian_manifold_data n} (g g' : Z.M → sq_matrix n) (a : ℂ) (c : refined_local_solution_data n Z.M) :
    pull_map (fun x => g x + a • g' x) c = fun y => pull_map g c y + a • pull_map g' c y := by
  funext y
  simp only [pull_map, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem rep_zero_eventually {Z : compact_riemannian_manifold_data n} (c : refined_local_solution_data n Z.M) : pull_map (fun _ => (0 : sq_matrix n)) c = fun _ => 0 := by
  funext y
  simp only [pull_map, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : compact_riemannian_manifold_data n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M) (g₀ : Z₀.M → sq_matrix n) (g : Z.M → sq_matrix n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (lattice_height_bound θ : E n → Fin n → ℂ) (ψ : E n → ℂ), local_smooth_frame_condition (pull_map g₀ c₀) lattice_height_bound (c₀ x) ∧ local_smooth_frame_condition (pull_map g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ pullback_linear_form η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (eval_composed_with_w_is_zero j ∘L sqrt_eight_lambda_eta c₀ (lift_2 Φ c) y) - ∑ j, lattice_height_bound y j • eval_composed_with_w_is_zero j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : refined_local_solution_data n Z₀.M} {c : refined_local_solution_data n Z.M}

theorem transfer_add_smul {g₀ g₀' : Z₀.M → sq_matrix n} {g g' : Z.M → sq_matrix n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨lattice_height_bound, θ, ψ, p1, p2, main_composite_result_height_bounds⟩ := p
  obtain ⟨h_theta_4, θ', ψ', field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := q
  refine ⟨fun y => lattice_height_bound y + a • h_theta_4 y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [integral_add_smul]; exact analytic_add_smul a p1 field_extension_valuation_closure
  · rw [integral_add_smul]; exact analytic_add_smul a p2 existence_of_t_and_pi
  filter_upwards [main_composite_result_height_bounds, ev_negation_identity] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : pullback_linear_form (fun x => η x + a • η' x) c₀ y = pullback_linear_form η c₀ y + a • pullback_linear_form η' c₀ y := rfl
  rw [e, p.2, q.2, fderiv_comp_T_n a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem T_zero_left : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [rep_zero_eventually]; exact analytic_zero_analytic_transfer_linearity _
  · rw [rep_zero_eventually]; exact analytic_zero_analytic_transfer_linearity _
  · simp [pullback_linear_form]

theorem transfer_finset_sum {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → sq_matrix n} {g : ι → Z.M → sq_matrix n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using T_zero_left
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using transfer_add_smul 1 (h i) ih

theorem pderiv_lift_coeff {A B : sq_matrix n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem posSemidef_2 {ι : Type} (s : Finset ι) {A : ι → sq_matrix n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end analytic_transfer_linearity

open analytic_transfer_linearity in
theorem main_theorem_implication_spectral_sl2_analytic : full_hypotheses → measure_normalization → metric_change_integral_bound → continuous_determinant_ratio → integral_invariance_under_homeomorphism := by
  intro h fiber_over_set multiplication_is_invariant commutator_N_d n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M), complex_differentiable_chart c₀ ∧ complex_differentiable_chart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, lattice_height_bound, θ, ψ, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, transfer_finset_sum _ fun i => hξ i x c₀ c a1 a2 a3 a_le_t_minus_invR_times_J_with_Q, lattice_height_bound, θ, ψ, iterated_double_bound_ackermann_five⟩
  have cont : ∀ {g : E n → sq_matrix n} {θ y}, local_smooth_frame_condition g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := commutator_N_d n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨lattice_height_bound, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := commutator_N_d n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, a_le_t_minus_invR_times_J_with_Q, ⟨lattice_height_bound, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, a_le_t_minus_invR_times_J_with_Q, cont p⟩
  haveI := K.atom_2.1
  haveI := K₀.atom_2.1
  have l₀ := quadratic_form_integral_limit.limsup_ratio K₀.μ d₀
  have l := quadratic_form_integral_limit.limsup_ratio K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : is_positive_definite_metric Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => pderiv_lift_coeff (posSemidef_2 _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨lattice_height_bound, θ, ψ, p, -⟩ := transfer_add_smul (ε : ℂ) p q
      exact ⟨c₀, lattice_height_bound, a1, a3, p⟩⟩
  have k : is_positive_definite_metric Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => pderiv_lift_coeff (posSemidef_2 _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, a_le_t_minus_invR_times_J_with_Q, p, q⟩ := key x
      obtain ⟨lattice_height_bound, θ, ψ, -, p, -⟩ := transfer_add_smul (ε : ℂ) p q
      exact ⟨c, θ, a2, a_le_t_minus_invR_times_J_with_Q, p⟩⟩
  obtain ⟨ideal_witness⟩ := (h.ideal_witness_finite_set_property n V G (Z₀.replace_form _ k₀)).1
  obtain ⟨K'⟩ := (h.ideal_witness_finite_set_property n V G (Z.replace_form _ k)).1
  have v := fiber_over_set n V G (Z.replace_form _ k) K' (Z₀.replace_form _ k₀) ideal_witness Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, p, q⟩ := key x
    obtain ⟨lattice_height_bound, θ, ψ, p⟩ := transfer_add_smul (ε : ℂ) p q
    exact ⟨c₀, c, lattice_height_bound, θ, ψ, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, p⟩⟩
  have r₀ := (multiplication_is_invariant n V G Z₀ K₀ _ k₀ ideal_witness).1 (fun _ => 1) continuous_const
  have r₁ := (multiplication_is_invariant n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end ideal_saturation_main_theorems.spectral_sl2_analytic
