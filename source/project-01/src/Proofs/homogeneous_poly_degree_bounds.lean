import Proofs.good_triples_height
import Proofs.homogenize_polynomial_ideal

set_option autoImplicit false
noncomputable section
namespace good_triples_height.A
open matrix_quadratic_form_bounds MvPolynomial approximation_growth_bounds approximation_growth_bounds.U.homogenize_polynomial_ideal

section
variable {K : Type} [Field K] [Algebra K ℂ] {σ : Type} [Fintype σ]
theorem loc_scale {P : MvPolynomial σ K} {k : ℕ} (h : P.IsHomogeneous k) (t : ℂ) (x : σ → ℂ) :
    aeval (t • x) P = t ^ k * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring
theorem mem_sub_pow {S : Set ℂ} {x : σ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial σ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  have h1 : (1 : ℂ) ∈ Submodule.span K (insert 1 S) := Submodule.subset_span (.inl rfl)
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h2 : ∑ i, d i ≤ e := by
    have := (le_totalDegree hd).trans h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
  clear h h2
  rw [pow_add, ← mul_one (∏ i, _), ← Finset.prod_pow_eq_pow_sum]
  refine Submodule.mul_mem_mul ?_ (by simpa using Submodule.pow_mem_pow _ h1 n)
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.subset_span (.inr (hx a))) _) ih
theorem aeval_fin_cons_decompose {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (y : ℂ) (x : Fin n → ℂ) :
    aeval (Fin.cons y x : Fin (n + 1) → ℂ) P = (finSuccEquiv K n P).eval₂ (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem coeff_totalDegree_leq {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    ((finSuccEquiv K n P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K n P).coeff k = 0
  · simp [h]
  · exact (Nat.le_add_right _ k).trans (totalDegree_coeff_finSuccEquiv_add_le P k h)
end

theorem lift {σ : Type} (K : Subfield ℂ) {P : MvPolynomial σ ℂ} {k : ℕ} (h : ∀ m, P.coeff m ∈ K) (hk : P.IsHomogeneous k) :
    ∃ P' : MvPolynomial σ K, P'.IsHomogeneous k ∧ (P' = 0 → P = 0) ∧ ∀ x : σ → ℂ, aeval x P' = eval x P := by
  classical
  have e : map (algebraMap K ℂ) (∑ m ∈ P.support, monomial m (⟨P.coeff m, h m⟩ : K)) = P := by
    rw [map_sum]; conv_rhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _
  refine ⟨_, IsHomogeneous.of_map (algebraMap K ℂ).injective (e.symm ▸ hk), fun h0 => by rw [← e, h0, map_zero], fun x => ?_⟩
  rw [aeval_def, ← eval_map, e]


variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
def ceil_t_pow (n : ℕ) : ℕ := 2 ^ ((n + 5) * (n + 1)) * (n + 1) ^ 2
theorem degree_bound_lower_polynomial_degree_bounds_2 (n : ℕ) : 32 * (n + 1) ^ 2 ≤ ceil_t_pow n :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by nlinarith))
omit [Fintype κ] in
theorem parametric_algebraic_dependence.mono {w ω ω' : ℕ} {W : Set A} (h : parametric_algebraic_dependence θ w ω W) (l : ω ≤ ω') : parametric_algebraic_dependence θ w ω' W := fun c =>
  let ⟨P, a, ⟨⟨k, b, d⟩, e⟩, f⟩ := h c; ⟨P, a, ⟨⟨k, b.trans l, d⟩, e⟩, f⟩
omit [Fintype κ] in
theorem monotone_fiber_count_bounds {ω ω' : ℕ} {W : Set A} (h : definable_set_via_polynomials Y θ Set.univ ω W) (l : ω ≤ ω') : definable_set_via_polynomials Y θ Set.univ ω' W :=
  let ⟨𝒢, a, b⟩ := h; ⟨𝒢, fun P hP => let ⟨⟨k, c, d⟩, e⟩ := a P hP; ⟨⟨k, c.trans l, d⟩, e⟩, b⟩
omit [Fintype κ] in
theorem inter_polynomial_degree_bounds_2 {ω : ℕ} {W W' : Set A} (h : definable_set_via_polynomials Y θ Set.univ ω W) (h' : definable_set_via_polynomials Y θ Set.univ ω W') :
    definable_set_via_polynomials Y θ Set.univ ω (W ∩ W') := by
  obtain ⟨𝒢, a, rfl⟩ := h
  obtain ⟨𝒢', b, rfl⟩ := h'
  exact ⟨𝒢 ∪ 𝒢', fun P hP => hP.elim (a P) (b P), Set.ext fun τ =>
    ⟨fun h => ⟨h.1.1, fun P hP => hP.elim (h.1.2 P) (h.2.2 P)⟩,
      fun h => ⟨⟨h.1, fun P hP => h.2 P (.inl hP)⟩, h.1, fun P hP => h.2 P (.inr hP)⟩⟩⟩

theorem vanishing_via_degree_bound (fx : lie_algebra_slice_axioms_bundle) (equiv_fin_to_finsupp : F.cone_data_transcendence_cone_existence Y θ 𝒯) {W : Set A} (hW : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : parametric_algebraic_dependence θ (F.dim Y (F.G_composition θ) W) ω W) {y : κ → ℂ} (residual_vector : y ≠ 0)
    (h : ∀ P, complex_structure_matrix Set.univ (ω ^ ceil_t_pow (Fintype.card κ)) P → (∀ τ ∈ W, eval (θ τ) P = 0) → aeval y P = 0)
    {f : MvPolynomial κ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (f1 : ∀ τ ∈ W, eval (θ τ) f = 0) : aeval y f = 0 := by
  classical
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ Y := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (equiv_fin_to_finsupp.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((fx.clifford_identities _ _ _ _ _ equiv_fin_to_finsupp).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_dim_eval : F.dim Y (F.G_composition θ) W = _ := (fx.dimension_equals_height_2 _ _ _ _ _ equiv_fin_to_finsupp).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := fx.smoothness_lifted _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_dim_eval.le
  rw [← h_dim_eval] at a2
  have mem : ∀ P, (∀ τ ∈ W, θ τ c₀ ≠ 0 → aeval (F.ratio_in_field θ c₀ τ) P = 0) → P ∈ F.regular_add_scalar θ c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  have pair_zero_eq_eq := homogeneous_vanishing_in_ideal_homogenize_polynomial_ideal hf c₀ f1
  generalize F.regular_add_scalar θ c₀ W = 𝔭 at pr hz hj mem pair_zero_eq_eq
  generalize F.dim Y (F.G_composition θ) W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine by_contra fun fin_rank_congruence => ?_
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (_root_.finSuccEquiv _).trans (_root_.finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := approximation_growth_bounds.X.bounded_degree_homogeneous_annihilator (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.ratio_in_field, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := ω) (by omega)
    (fun a => by
      obtain ⟨P, p2, ⟨⟨m, m1, rho_inv_mul_eq_one⟩, -⟩, primrec2_pair_fst⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1, rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, rho_inv_mul_eq_one.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := approximation_growth_bounds.X.homogeneous_ideal_kernel_containment rho_inv_mul_eq_one (θ τ c₀)⁻¹ (θ τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (θ τ ∘ _) P = 0 from primrec2_pair_fst τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) residual_vector hf ((ev f).2 pair_zero_eq_eq) fin_rank_congruence

  refine card_le_two_pow_threshold (h f' ⟨⟨n, n1.trans ?_, box_power⟩, fun _ => trivial⟩ fun τ hτ => (hz.ge hτ).2 f' ((ev f').1 box_scalar_multiple) n box_power)
  have k := degree_bound_lower_polynomial_degree_bounds_2 (Fintype.card κ)
  generalize Fintype.card κ = N at *
  have h5 : (w + 1 + 1) * ((w + 1 + 1) * 1) * (N * ω) + 1 ≤ ω ^ 5 :=
    calc _ ≤ ω * (ω * 1) * (ω * ω) + 1 := by gcongr <;> omega
      _ ≤ ω ^ 4 * 2 := by have := Nat.pow_pos (n := 4) (show 0 < ω by omega); nlinarith
      _ ≤ ω ^ 4 * ω := by gcongr; omega
  calc _ ≤ ω * (ω ^ N * (ω ^ 5) ^ (N + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))))
    _ = ω ^ (6 * (N + 1)) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem from_degree_bound (fx : lie_algebra_slice_axioms_bundle) (equiv_fin_to_finsupp : F.cone_data_transcendence_cone_existence Y θ 𝒯) {W : Set A} (hW : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : parametric_algebraic_dependence θ (F.dim Y (F.G_composition θ) W) ω W) : definable_set_via_polynomials Y θ Set.univ (ω ^ ceil_t_pow (Fintype.card κ)) W := by
  obtain ⟨T, t1, t2⟩ := hW.1
  refine ⟨{P | complex_structure_matrix Set.univ (ω ^ ceil_t_pow (Fintype.card κ)) P ∧ ∀ τ ∈ W, eval (θ τ) P = 0}, fun P h => h.1,
    Set.Subset.antisymm (fun τ h => ⟨(t2.le h).1, fun P p => p.2 τ h⟩) fun τ h => t2.ge ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨k, P, a, -, rfl⟩ := t1 hf
  exact vanishing_via_degree_bound fx equiv_fin_to_finsupp hW hω hd (equiv_fin_to_finsupp.ne τ h.1) (fun Q b c => h.2 Q ⟨b, c⟩) a fun σ s => (t2.le s).2 _ hf

theorem linear_relation_at_power_level (fx : lie_algebra_slice_axioms_bundle) (equiv_fin_to_finsupp : F.cone_data_transcendence_cone_existence Y θ 𝒯) (hW : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) Y) {ω : ℕ} (hω : Fintype.card κ + 2 ≤ ω)
    (hd : parametric_algebraic_dependence θ (F.dim Y (F.G_composition θ) Y) ω Y) : bezout_coprime_data Y θ 𝒯 (ω ^ ceil_t_pow (Fintype.card κ)) := fun c₀ => by
  refine ⟨insert (X c₀ - 1) {P | complex_structure_matrix Set.univ (ω ^ ceil_t_pow (Fintype.card κ)) P ∧ ∀ τ ∈ Y, eval (θ τ) P = 0}, ?_,
    fun T hT x a b => ?_⟩
  · rintro f (rfl | ⟨⟨⟨k, nat_index_eq, pair_two_eq_add⟩, -⟩, h⟩)
    · refine ⟨(totalDegree_sub _ _).trans (by simpa using Nat.one_le_pow (ceil_t_pow (Fintype.card κ)) ω (by omega)), ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      simp [F.ratio_in_field, hτ.2]
    · exact ⟨pair_two_eq_add.totalDegree_le.trans nat_index_eq, homogeneous_vanishing_in_ideal_homogenize_polynomial_ideal pair_two_eq_add c₀ h⟩
  · have x1 : x c₀ = 1 := by simpa [sub_eq_zero] using a _ (.inl rfl)
    have x0 : x ≠ 0 := fun h => by simp [h] at x1
    obtain ⟨τ, hτ, s, -, rfl⟩ := equiv_fin_to_finsupp.image x x0 ⟨T, hT, b⟩ fun k P p1 p2 =>
      vanishing_via_degree_bound fx equiv_fin_to_finsupp hW hω hd x0 (fun Q b c => a Q (.inr ⟨b, c⟩)) p1 p2
    have h0 : θ τ c₀ ≠ 0 := fun h => by simp [h] at x1
    refine ⟨τ, hτ, h0, _root_.funext fun c => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at x1 ⊢
    rw [F.ratio_in_field, div_eq_iff h0]; linear_combination (-θ τ c) * x1

abbrev prime_ideal_containment_set (Y : Set A) (θ : A → κ → ℂ) (V W : Set A) : Prop := Maximal (fun W => F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) W ∧ W ⊆ V) W

theorem fiber_card_bound_and_dim_bound (fx : lie_algebra_slice_axioms_bundle) (hM : F.cone_data_transcendence_cone_existence Y θ 𝒯) {b δ : ℕ} (hE : bezout_coprime_data Y θ 𝒯 b) (hb : b + 1 ≤ δ) (hn : Fintype.card κ + 2 ≤ δ)
    {V : Set A} (hV : definable_set_via_polynomials Y θ Set.univ δ V) : {W | prime_ideal_containment_set Y θ V W}.ncard ≤ δ ^ ceil_t_pow (Fintype.card κ) ∧
      ∀ W, prime_ideal_containment_set Y θ V W → parametric_algebraic_dependence θ (F.dim Y (F.G_composition θ) W) (δ ^ ceil_t_pow (Fintype.card κ)) W := by
  obtain ⟨𝒢, g1, hV⟩ := hV
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn ⊢
  have sY : ∀ W, prime_ideal_containment_set Y θ V W → W ⊆ Y := fun W h τ t => (hV.le (h.1.2 t)).1
  choose! q field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using fun W (h : prime_ideal_containment_set Y θ V W) => span_set fx hM e h.1.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ d → 1 ≤ d → (∀ W, prime_ideal_containment_set Y θ V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ d ∧ (∀ F ∈ Fs, transcendence_approximation_main.is_pull_family ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) d
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | prime_ideal_containment_set Y θ V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
    ⟨{G}, (Finset.card_singleton G).trans_le a3, fun F hF => by
      rw [Finset.mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, Finset.subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, Finset.mem_singleton_self G, a_le_t_minus_invR_times_J_with_Q W h l⟩⟩
  obtain ⟨-, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := transcendence_approximation_main.ideal_decomposition_implies_prime_chain_bound (transcendence_approximation_main.implication_chain_2 transcendence_approximation_main.approximate_derivation_structure transcendence_approximation_main.comm_square_over_spec) n δ ⊤ (fun x => x)
    (q '' {W | prime_ideal_containment_set Y θ V W}) (by omega) (by omega) monotone_id (fun _ => le_rfl) (Set.forall_mem_image.2 field_extension_valuation_closure)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, prime_ideal_containment_set Y θ V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W, h, l⟩ := ex
      obtain ⟨τ, hτ⟩ := h.1.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, -⟩ := pair_index_to_nat fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ h hτ) l.le (ev_negation_identity _ h)
      · exact one G a1 a2 (by omega) fun W h l => a3 _ W (sY W h) (existence_of_t_and_pi W h) (ev_negation_identity W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · have c1 : W ⊆ V' := vanishing_transfer_implies_subset v1.1 h.1.1.1 fun Q k a b => (ev_negation_identity W h Q k a).1 (l.le ((v2 Q k a).2 b))
        have c2 : V' ⊆ W := h.2 ⟨v1, fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => by
          obtain ⟨⟨k, -, pair_two_eq_add⟩, -⟩ := g1 P a
          exact (v2 P k pair_two_eq_add).1 (c P a) σ s⟩⟩ c1
        exact absurd (le_of_log_le_log (existence_of_t_and_pi W h) (ev_negation_identity W h) (c1.antisymm c2 ▸ v2)) l.not_ge
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, nat_index_eq, pair_two_eq_add⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (pair_two_eq_add.totalDegree_le.trans (by omega)))
          (by omega) fun W h _ => (ev_negation_identity W h P k pair_two_eq_add).2 fun σ s => (hV.le (h.1.2 s)).2 P a
  have eq : ∀ {W W' r}, F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) W → F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) W' → compatibility_condition_extension_data_boundedness θ e r W → compatibility_condition_extension_data_boundedness θ e r W' → W = W' :=
    fun a b c d => (vanishing_transfer_implies_subset b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (vanishing_transfer_implies_subset a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | prime_ideal_containment_set Y θ V W} := fun W h W' h' z => eq h.1.1 h'.1.1 (ev_negation_identity W h) (z ▸ ev_negation_identity W' h')
  have u : ((fun e => e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 = δ ^ ceil_t_pow n := by
    rw [pow_iterate, ← pow_mul, ← pow_mul, ceil_t_pow]
  have primrec_snd_unpair : δ ≤ δ ^ ceil_t_pow n := Nat.le_self_pow (by unfold ceil_t_pow; positivity) _
  refine ⟨(inj.ncard_image.ge.trans t2).trans u.le, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := pair_index_to_nat fx hM hE (hb.trans primrec_snd_unpair) e (field_extension_valuation_closure W h) (transcendence_approximation_main.R.monotone_property_in_exponent
    ((Nat.le_self_pow (by positivity) _).trans u.le) (bound_on_bind_one_pow_height_bound_parameters _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (ev_negation_identity W h)
  · exact absurd (a3 _ W (sY W h) (existence_of_t_and_pi W h) (ev_negation_identity W h) le_rfl) a1
  · obtain rfl := eq h.1.1 v1 (ev_negation_identity W h) v2
    intro c
    obtain ⟨e', P, p1, p2, ⟨⟨k, nat_index_eq, pair_two_eq_add⟩, main_composite_result_height_bounds⟩, primrec2_pair_fst⟩ := v3 c
    exact ⟨P, p2, ⟨⟨k, nat_index_eq.trans (Nat.cast_le.1 p1), pair_two_eq_add⟩, main_composite_result_height_bounds⟩, primrec2_pair_fst⟩

end good_triples_height.A
