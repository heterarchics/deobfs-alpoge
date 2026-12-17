import Proofs.analytic_path_lifting
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)

section
variable {X Y : Type} {r : X → X → Prop} {k m : ℕ} {a b c : X}
theorem relation_base_case_iff_equality : relation_path_of_length r 0 a b ↔ a = b :=
  ⟨fun ⟨_, h0, h1, _⟩ => h0.symm.trans h1, fun h => ⟨fun _ => a, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
theorem relation_path_successor_decomposition : relation_path_of_length r (k + 1) a c ↔ ∃ b, relation_path_of_length r k a b ∧ r b c := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    exact ⟨x k, ⟨x, h0, rfl, fun i hi => h2 i (by omega)⟩, h1 ▸ h2 k (by omega)⟩
  · rintro ⟨b, ⟨x, h0, h1, h2⟩, h3⟩
    refine ⟨fun i => if i ≤ k then x i else c, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases h : i < k
    · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
    · obtain rfl : i = k := by omega
      simpa [h1] using h3
theorem relation_path_length_one_iff : relation_path_of_length r 1 a b ↔ r a b := by simp [relation_path_successor_decomposition, relation_base_case_iff_equality]
theorem relation_path_of_length.pad_prefix (final_assembly_result : k ≤ m) (hb : r b b) (h : relation_path_of_length r k a b) : relation_path_of_length r m a b := by
  induction m, final_assembly_result using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact relation_path_successor_decomposition.2 ⟨b, ih, hb⟩
theorem relation_path_of_length.trans (h : relation_path_of_length r k a b) (h' : relation_path_of_length r m b c) : relation_path_of_length r (k + m) a c := by
  induction m generalizing c with
  | zero => exact relation_base_case_iff_equality.1 h' ▸ h
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := relation_path_successor_decomposition.1 h'
    exact relation_path_successor_decomposition.2 ⟨y, ih h1, h2⟩
theorem relation_path_of_length.symm (hs : ∀ x y, r x y → r y x) (h : relation_path_of_length r k a b) : relation_path_of_length r k b a := by
  induction k generalizing b with
  | zero => exact relation_base_case_iff_equality.2 (relation_base_case_iff_equality.1 h).symm
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := relation_path_successor_decomposition.1 h
    rw [add_comm]
    exact (relation_path_length_one_iff.2 (hs _ _ h2)).trans (ih h1)
theorem relation_path_of_length.map {r' : Y → Y → Prop} (f : X → Y) (hf : ∀ x y, r x y → r' (f x) (f y)) (h : relation_path_of_length r k a b) :
    relation_path_of_length r' k (f a) (f b) := by
  obtain ⟨x, h0, h1, h2⟩ := h
  exact ⟨fun i => f (x i), congrArg f h0, congrArg f h1, fun i hi => hf _ _ (h2 i hi)⟩
theorem relation_path_of_length.flat (h : relation_path_of_length (relation_path_of_length r k) m a b) : relation_path_of_length r (m * k) a b := by
  induction m generalizing b with
  | zero => rw [zero_mul]; exact relation_base_case_iff_equality.2 (relation_base_case_iff_equality.1 h)
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := relation_path_successor_decomposition.1 h
    rw [Nat.succ_mul]
    exact (ih h1).trans h2
theorem rel_pow_refl (hb : r b b) : relation_path_of_length r k b b := (relation_base_case_iff_equality.2 rfl).pad_prefix (Nat.zero_le _) hb
end

theorem relation_power_axioms_holds : additive_combinatorics_sieve := fun _ _ _ _ _ _ _ _ _ =>
  ⟨relation_path_of_length.pad_prefix, relation_path_of_length.trans, relation_path_of_length.symm, relation_path_length_one_iff.symm, relation_path_of_length.map, relation_path_of_length.flat⟩

theorem main_result_95 : group_generation_from_axioms := by
  classical
  intro _ G X _ _ r F section_retraction_structure T k f₀ hr hs hi hF height_product_bound hj hT h0
  set A := relation_path_of_length r (2 * k + 1) with hA
  have is_compatible_galois_descent_and_valuation_bounds : ∀ x, A x x := fun x => rel_pow_refl (hr x)
  have As : ∀ x y, A x y → A y x := fun x y h => h.symm hs
  have analytic_function_algebraic_dependence : ∀ (γ : G) x y, A x y → A (γ • x) (γ • y) := fun γ x y h => h.map _ (hi γ)
  have ind : ∀ Q : X → Prop, Q f₀ → (∀ f ∈ F, ∀ f' ∈ F, Q f → A f f' → Q f') → ∀ f ∈ F, Q f := by
    intro Q q0 qs f hf
    have : ∀ x, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ section_retraction_structure ∧ y ∈ section_retraction_structure) f₀ x →
        ∀ f ∈ F, relation_path_of_length r k x f → Q f := by
      intro x hx
      induction hx with
      | refl => exact fun f hf h => qs _ h0 _ hf q0 (h.pad_prefix (by omega) (hr _))
      | tail _ h2 ih =>
        intro f hf h
        obtain ⟨f1, hf1, h1⟩ := height_product_bound _ h2.2.1
        refine qs _ hf1 _ hf (ih _ hf1 h1) ?_
        have := ((h1.symm hs).trans (relation_path_length_one_iff.2 h2.1)).trans h
        rwa [show k + 1 + k = 2 * k + 1 by ring] at this
    exact this f (hj _ h0 _ hf) f hf (rel_pow_refl (hr _))
  let B : ℕ → X → Prop := fun j f => ∃ γ : G, relation_path_of_length A j f₀ (γ • f)
  have poly_bounded_at : ∀ j f, B j f → B (j + 1) f := fun j f ⟨γ, h⟩ => ⟨γ, h.pad_prefix (by omega) (is_compatible_galois_descent_and_valuation_bounds _)⟩
  have integral_inverse_pair : ∀ j (γ : G) f, B j (γ • f) ↔ B j f := fun j γ f =>
    ⟨fun ⟨δ, h⟩ => ⟨δ * γ, by rwa [mul_smul]⟩, fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have e_base_sequence : ∀ j, B j f₀ := fun j => ⟨1, by rw [one_smul]; exact rel_pow_refl (is_compatible_galois_descent_and_valuation_bounds _)⟩
  have grow_function : ∀ j, (∀ f ∈ F, B j f) ∨ j + 1 ≤ (T.filter (B j)).card := by
    intro j
    induction j with
    | zero =>
      obtain ⟨γ, hγ⟩ := hT _ h0
      exact Or.inr (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hγ, (integral_inverse_pair _ _ _).2 (e_base_sequence _)⟩⟩)
    | succ j ih =>
      rcases ih with ih | ih
      · exact Or.inl fun f hf => poly_bounded_at _ _ (ih f hf)
      by_cases hc : ∀ f ∈ F, B (j + 1) f → B j f
      · refine Or.inl fun f hf => poly_bounded_at _ _ (ind (B j) (e_base_sequence _) ?_ f hf)
        rintro f _ f' hf' ⟨γ, h⟩ ha
        exact hc _ hf' ⟨γ, relation_path_successor_decomposition.2 ⟨_, h, analytic_function_algebraic_dependence γ _ _ ha⟩⟩
      · push Not at hc
        obtain ⟨f, hf, h1, h2⟩ := hc
        obtain ⟨γ, hγ⟩ := hT _ hf
        refine Or.inr (lt_of_le_of_lt ih (Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩))
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, poly_bounded_at _ _ (Finset.mem_filter.1 ht).2⟩
        · exact h2 ((integral_inverse_pair _ _ _).1 (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hγ, (integral_inverse_pair _ _ _).2 h1⟩))).2)
  have all : ∀ f ∈ F, B T.card f := (grow_function T.card).resolve_right fun h => by
    have := Finset.card_filter_le T (B T.card)
    omega
  refine ⟨?_, fun f hf => ?_⟩
  · rw [eq_top_iff]
    intro γ _
    have := ind (fun y => ∀ γ' : G, relation_path_of_length A T.card f₀ (γ' • y) → γ'⁻¹ ∈ Submonoid.closure
      {γ : G | relation_path_of_length r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)}) ?_ ?_ (γ • f₀) (hF _ _ h0) γ⁻¹
      (by rw [inv_smul_smul]; exact rel_pow_refl (is_compatible_galois_descent_and_valuation_bounds _))
    · simpa using this
    · intro γ' h
      refine Submonoid.subset_closure (relation_path_of_length.flat ?_)
      have := (h.map _ (analytic_function_algebraic_dependence γ'⁻¹)).symm As
      rw [inv_smul_smul] at this
      exact this.pad_prefix (by omega) (is_compatible_galois_descent_and_valuation_bounds _)
    · intro f hf f' _ ih ha γ' h
      obtain ⟨γ₁, h1⟩ := all f hf
      rw [show γ'⁻¹ = γ₁⁻¹ * (γ₁ * γ'⁻¹) by group]
      refine mul_mem (ih _ h1) (Submonoid.subset_closure (relation_path_of_length.flat ?_))
      have h2 := (h.map _ (analytic_function_algebraic_dependence (γ₁ * γ'⁻¹))).symm As
      rw [mul_smul γ₁ γ'⁻¹ (γ' • f'), inv_smul_smul] at h2
      have := (h1.trans (relation_path_length_one_iff.2 (analytic_function_algebraic_dependence γ₁ _ _ ha))).trans h2
      rwa [show T.card + 1 + T.card = 2 * T.card + 1 by ring] at this
  · obtain ⟨γ, h⟩ := all f hf
    exact ⟨γ, relation_path_of_length.flat (h.pad_prefix (by omega) (is_compatible_galois_descent_and_valuation_bounds _))⟩

def affine_substitution_poly {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) h
theorem affine_substitution_eval {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) (t : ℂ) :
    (affine_substitution_poly h b o).eval t = eval (b + t • o) h := by
  unfold affine_substitution_poly
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i))) h = _
  congr 2
  funext i
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl
theorem affine_substitution_nonzero {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    affine_substitution_poly h b o ≠ 0 := fun h0 => hb (by
  have := affine_substitution_eval h b o 0
  rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact this.symm)
theorem roots_eq_finset_roots {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    weight_ker_subgroup h b o = ((affine_substitution_poly h b o).roots.toFinset : Set ℂ) := by
  ext t
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (affine_substitution_nonzero hb o), Polynomial.IsRoot, affine_substitution_eval]
  rfl
theorem roots_finite {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    (weight_ker_subgroup h b o).Finite := roots_eq_finset_roots hb o ▸ Finset.finite_toSet _

theorem nonvanishing_set_preconnected_dense_holds : nonvanishing_set_preconnected_dense := by
  intro d _ D b w r hD
  constructor
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hfin := roots_finite hx.2 (y - x)
    let γ : ℝ → ℝ → d → ℂ := fun s t => x + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * I) • (y - x)
    have hγ : Continuous fun z : ℝ × ℝ => γ z.1 z.2 := by simp only [γ]; fun_prop
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ ball w r := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      have := (convex_ball w r).add_smul_sub_mem hx.1 hy.1 ht
      simpa [γ] using this
    obtain ⟨s, hs, hs'⟩ := ((infinite_of_mem_nhds (0 : ℝ) homogeneous_form_eval_diophantine_approximation_main_2).sdiff
      (hfin.image fun p => p.im / (p.re * (1 - p.re)))).nonempty
    refine ⟨γ s '' Set.Icc 0 1, ?_, ⟨0, by simp, by simp [γ]⟩, ⟨1, by simp, by simp [γ]⟩,
      isPreconnected_Icc.image _ (hγ.comp (Continuous.prodMk_right s)).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hs t ht, fun h0 => ?_⟩
    have t0 : t ≠ 0 := by rintro rfl; exact hx.2 (by simpa [γ] using h0)
    have t1 : 1 - t ≠ 0 := by
      intro h1
      obtain rfl : t = 1 := by linarith
      exact hy.2 (by simpa [γ] using h0)
    refine hs' ⟨(t : ℂ) + (s * (t * (1 - t)) : ℝ) * I, ?_, ?_⟩
    · show eval _ D = 0
      rw [← h0]; congr 2; simp only [γ]; abel
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, add_re, mul_re, mul_zero, mul_one, add_zero,
        zero_add, sub_zero]
      exact mul_div_cancel_right₀ _ (mul_ne_zero t0 t1)
  · obtain ⟨x0, hx0⟩ : ∃ x0, eval x0 D ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hD (MvPolynomial.funext fun x => by simpa using hc x)
    intro z
    have hd := (roots_finite hx0 (z - b - x0)).countable.dense_compl ℝ 1
    have := map_mem_closure (f := fun t : ℂ => b + (x0 + t • (z - b - x0))) (t := {x | eval (x - b) D ≠ 0})
      (by fun_prop) hd (fun t ht => by simpa [weight_ker_subgroup] using ht)
    simpa using this

theorem analytic_composition_gamma (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) {g : ℕ} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : multiplicative_submultiplicative g)
    {σ : E → approximation_structure_probabilistic_independence_bounds g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ transcendence_flatness_framework g) :
    AnalyticAt ℂ (fun y => fiber_action_on_point γ (σ y)) x :=
  ((((h_main_implication g).2.2 γ).1 _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem local_analytic_section_number_theoretic_transfer (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)} (hc : good_set_conditions h S Γ) (hH : all_second_components_in_X S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => fiber_action_on_point γ (σ x), fun x hx => analytic_composition_gamma h_main_implication γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.u_range_countable γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer
