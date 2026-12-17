module
public import Proofs.witt_eval_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K]

private def private_index_pair_constructor (i : ι) : tree_node_tree_pullback_submodule fun _ : ι => 2 := ⟨(i, 0), Nat.two_pos⟩

private theorem index_embedding_injective_ball_containment_transcendence : Function.Injective (private_index_pair_constructor (ι := ι)) := fun i j h => by
  simpa [private_index_pair_constructor] using congrArg (fun v : tree_node_tree_pullback_submodule fun _ : ι => 2 => v.1.1) h

variable (K) in
private def aeval_rename_hom {σ : Type} (f : σ → ι) : MvPolynomial σ ℤ →+* computable_with_exp_bound K fun _ : ι => 2 :=
  (aeval fun s => (X (private_index_pair_constructor (f s)) : computable_with_exp_bound K fun _ : ι => 2)).toRingHom

private theorem weight_single_index_x (i : ι) (k : ℕ) :
    field_extension_degree p 1 (Finsupp.single (private_index_pair_constructor i) k) = k / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [field_extension_degree, Finsupp.weight_single]
  simp only [monomial_weight, private_index_pair_constructor, Pi.one_apply, one_mul, nsmul_eq_mul, zero_add, pow_one]
  field_simp

private theorem weight_mapped_domain {σ : Type} (f : σ → ι) (n : σ →₀ ℕ) :
    field_extension_degree p 1 (n.mapDomain fun s => private_index_pair_constructor (f s)) = n.degree / p := by
  induction n using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add n n' hn hn' => rw [Finsupp.mapDomain_add, weighted_sum_additive_in_finsupp, hn, hn', map_add]; push_cast; ring
  | single s k => rw [Finsupp.mapDomain_single, weight_single_index_x, Finsupp.degree_single]

omit [Fact p.Prime] in
private theorem aeval_rename_hom_eq {σ : Type} (f : σ → ι) (c : MvPolynomial σ ℤ) :
    aeval_rename_hom K f c = rename (fun s => private_index_pair_constructor (f s)) (map (Int.castRingHom K) c) := by
  induction c using MvPolynomial.induction_on with
  | C n => simp [aeval_rename_hom]
  | add c c' hc hc' => rw [map_add, hc, hc', map_add, map_add]
  | mul_X c s hc => rw [map_mul, map_mul, map_mul, hc]; simp [aeval_rename_hom]

private theorem aeval_image_in_weight_module {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (c : MvPolynomial σ ℤ) : aeval_rename_hom K f c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c.totalDegree / p) := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [aeval_rename_hom_eq, support_rename_of_injective (f := fun s => private_index_pair_constructor (f s))
    (index_embedding_injective_ball_containment_transcendence.comp hf)] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
  rw [weight_mapped_domain]
  gcongr
  exact_mod_cast le_totalDegree (support_map_subset _ _ hn)

private theorem coeff_zero_eq_aeval_id (f : MvPolynomial ι ℤ) :
    (def_witt_eval_poly p K f).coeff 0 = aeval_rename_hom K id f := by
  have h := DFunLike.congr_fun
    (comp_aeval (R := ℤ) (teichm_ller_lift p (fun _ : ι => 2) K)
      (WittVector.constantCoeff (p := p)).toIntAlgHom) f
  refine (WittVector.constantCoeff_apply _).symm.trans (h.trans ?_)
  simp [aeval_rename_hom, teichm_ller_lift, private_index_pair_constructor, WittVector.constantCoeff_apply]
  rfl

private theorem coeff_zero_of_rel (𝒟 : decomposition_data_ball_containment_transcendence ι) (l : {l // l ∉ 𝒟.T}) :
    (def_witt_eval_poly p K (𝒟.rel l)).coeff 0 =
      (𝒟.ν l).eval₂ (aeval_rename_hom K Subtype.val) (X (private_index_pair_constructor l.1)) := by
  rw [coeff_zero_eq_aeval_id, decomposition_data_ball_containment_transcendence.rel, eval_multivar_poly_at_point, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (fun n => by simp [aeval_rename_hom]) fun i => by simp [aeval_rename_hom]
  · simp [aeval_rename_hom]

private theorem lead_pow_product_formula [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (g : ℕ) :
    def_witt_coeff_power p K 𝒟.lead ^ g = ∏ l, aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) := by
  rw [def_witt_coeff_power, coeff_zero_eq_aeval_id, decomposition_data_ball_containment_transcendence.lead, map_prod, ← pow_mul, ← Finset.prod_pow,
    mul_comm p g]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [aeval_rename_hom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rfl

private theorem monomial_mul_eval_support {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (u : ι) (m : grid_index_type fun _ : ι => 2) (ν : Polynomial (MvPolynomial σ ℤ)) :
    monomial m (1 : K) * ν.eval₂ (aeval_rename_hom K f) (X (private_index_pair_constructor u)) ∈ restrictSupport K
      {a | ∃ i, ∃ n ∈ (ν.coeff i).support,
        a = m + n.mapDomain (fun s => private_index_pair_constructor (f s)) + Finsupp.single (private_index_pair_constructor u) i} := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_restrictSupport_iff]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
  rw [aeval_rename_hom_eq, support_rename_of_injective (f := fun s => private_index_pair_constructor (f s))
    (index_embedding_injective_ball_containment_transcendence.comp hf)] at hc₁
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc₁
  rw [X_pow_eq_monomial] at hc₂
  rw [Finset.mem_singleton.1 (support_monomial_subset hb),
    Finset.mem_singleton.1 (support_monomial_subset hc₂)]
  exact ⟨i, n, support_map_subset _ _ hn, by rw [add_assoc]⟩

private theorem weight_erase_add_bound {σ : Type} (f : σ → ι) (u : ι) (m : grid_index_type fun _ : ι => 2)
    (n : σ →₀ ℕ) (i : ℕ) {D : ℝ} {b : ℕ} (hm : field_extension_degree p 1 m ≤ D) (hn : n.degree + i ≤ b * p) :
    field_extension_degree p 1 (m.erase (private_index_pair_constructor u) + n.mapDomain (fun s => private_index_pair_constructor (f s)) +
      Finsupp.single (private_index_pair_constructor u) i) ≤ D + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hsplit := congrArg (field_extension_degree p 1) (Finsupp.single_add_erase (private_index_pair_constructor u) m)
  rw [weighted_sum_additive_in_finsupp, weight_single_index_x] at hsplit
  have hk : (0 : ℝ) ≤ m (private_index_pair_constructor u) / p := by positivity
  have hn' : ((n.degree : ℝ) + i) / p ≤ b := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hn
  rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weight_mapped_domain, weight_single_index_x, add_assoc, ← add_div]
  linarith

private def replace {σ : Type} (f : σ → ι) (u : ι) (B : computable_with_exp_bound K fun _ : ι => 2)
    (P : ℕ → Polynomial (MvPolynomial σ ℤ)) : computable_with_exp_bound K fun _ : ι => 2 :=
  ∑ m ∈ B.support, B.coeff m • (monomial (m.erase (private_index_pair_constructor u)) (1 : K) *
    (P (m (private_index_pair_constructor u))).eval₂ (aeval_rename_hom K f) (X (private_index_pair_constructor u)))

private theorem replace_support_bound {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    (B : computable_with_exp_bound K fun _ : ι => 2) (P : ℕ → Polynomial (MvPolynomial σ ℤ)) :
    replace f u B P ∈ restrictSupport K {a | ∃ m ∈ B.support, ∃ i,
      ∃ n ∈ ((P (m (private_index_pair_constructor u))).coeff i).support, a = m.erase (private_index_pair_constructor u) +
        n.mapDomain (fun s => private_index_pair_constructor (f s)) + Finsupp.single (private_index_pair_constructor u) i} :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (restrictSupport_mono K
    (by rintro _ ⟨i, n, hn, ha⟩; exact ⟨m, hm, i, n, hn, ha⟩) (monomial_mul_eval_support hf u _ _))

private theorem replace_weight_bound {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    {B : computable_with_exp_bound K fun _ : ι => 2} {P : ℕ → Polynomial (MvPolynomial σ ℤ)} {D : ℝ} {b : ℕ}
    (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D) (hP : ∀ m ∈ B.support, ∀ i,
      ∀ n ∈ ((P (m (private_index_pair_constructor u))).coeff i).support, n.degree + i ≤ b * p) :
    replace f u B P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (D + b) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replace_support_bound hf u B P) ha
  exact weight_erase_add_bound f u m n i (mem_closed_sublevel_iff.1 hB m hm) (hP m hm i n hn)

private theorem norm_set_monotone_root_height_bounds_3 {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem submodule_ideal_ball_mono {H : Submodule K (computable_with_exp_bound K fun _ : ι => 2)} {γ γ' : ℝ} (h : γ ≤ γ') :
    H * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ ≤ H * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ' :=
  mul_le_mul' le_rfl (norm_set_monotone_root_height_bounds_3 h)

private theorem mem_ball_mul_of_mem_ball {H : Submodule K (computable_with_exp_bound K fun _ : ι => 2)} {x y : computable_with_exp_bound K fun _ : ι => 2}
    {γ γ' : ℝ} (hx : x ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ') :
    x * y ∈ H * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun h hh d hd => ?_) fun u u' hu hu' => ?_
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hh (norm_set_mul hd hy)
  · rw [add_mul]
    exact add_mem hu hu'

private theorem division_by_polynomial_in_ball (house_pow_le_pow_house : division_with_coefficient_bound) {σ : Type} {f : σ → ι}
    (hf : Function.Injective f) (u : ι) (hu : ∀ s, f s ≠ u) {g : ℕ}
    {ν : Polynomial (MvPolynomial σ ℤ)} (hν : bounded_univariate_poly_of_mv g ν) (hN : 0 < ν.natDegree) {D : ℝ}
    {B : computable_with_exp_bound K fun _ : ι => 2} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D)
    (he : ∀ m ∈ B.support, m (private_index_pair_constructor u) ≤ g * p) :
    ∃ Q R : computable_with_exp_bound K fun _ : ι => 2, aeval_rename_hom K f ν.leadingCoeff ^ (g * p) * B =
      Q * ν.eval₂ (aeval_rename_hom K f) (X (private_index_pair_constructor u)) + R ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧ ∀ a ∈ R.support, a (private_index_pair_constructor u) < ν.natDegree ∧
        ∃ m ∈ B.support, ∀ w, w ≠ u → (∀ s, f s ≠ w) → a (private_index_pair_constructor w) = m (private_index_pair_constructor w) := by
  classical
  have log_height_division_bound : ∀ j, ∃ q r : Polynomial (MvPolynomial σ ℤ), j ≤ g * p →
      Polynomial.C ν.leadingCoeff ^ (g * p) * Polynomial.X ^ j = q * ν + r ∧
        r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
        ∀ k, main_estimates_and_descent (g * p * (g + 1)) (q.coeff k) ∧ main_estimates_and_descent (g * p * (g + 1)) (r.coeff k) := by
    intro j
    by_cases hj : j ≤ g * p
    · obtain ⟨q, r, h₁, h₂, h₃, h₄, -⟩ := house_pow_le_pow_house σ g (g * p) j ν hν hN hj
      exact ⟨q, r, fun _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose q r hqr using log_height_division_bound
  have hgp : g ≤ g * p := Nat.le_mul_of_pos_right g (Fact.out : p.Prime).pos
  have hsize : g * p * (g + 1) + g * p = g * (g + 2) * p := by ring
  have kernel_nonzero : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      i ≤ P.natDegree := fun P i n hn =>
    Polynomial.le_natDegree_of_ne_zero fun h0 => by simp [h0] at hn
  have h_deg : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      main_estimates_and_descent (g * p * (g + 1)) (P.coeff i) → n.degree ≤ g * p * (g + 1) := fun P i n hn hb =>
    (le_totalDegree hn).trans hb.1
  refine ⟨replace f u B q, replace f u B r, ?_, replace_weight_bound hf u hB fun m hm i n hn => ?_,
    replace_weight_bound hf u hB fun m hm i n hn => ?_, fun a ha => ?_⟩
  · conv_lhs => rw [as_sum B]
    rw [replace, replace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : monomial m (B.coeff m) = C (B.coeff m) * monomial
        (m.erase (private_index_pair_constructor u) + Finsupp.single (private_index_pair_constructor u) (m (private_index_pair_constructor u))) 1 := by
      rw [C_mul_monomial, mul_one, add_comm, Finsupp.single_add_erase]
    have key := congrArg (Polynomial.eval₂ (aeval_rename_hom K f) (X (private_index_pair_constructor u))) (hqr _ (he m hm)).1
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at key
    rw [hm', monomial_add_single, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination (C (B.coeff m) * monomial (m.erase (private_index_pair_constructor u)) (1 : K)) * key
  · have h₁ := h_deg _ i n hn ((hqr _ (he m hm)).2.2.2 i).1
    have h₂ := (kernel_nonzero _ i n hn).trans (hqr _ (he m hm)).2.2.1
    linarith [he m hm]
  · have h₁ := h_deg _ i n hn ((hqr _ (he m hm)).2.2.2 i).2
    have h₂ := (kernel_nonzero _ i n hn).trans_lt (hqr _ (he m hm)).2.1
    linarith [hν.1]
  · obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replace_support_bound hf u B r) ha
    have hrange : ∀ w, (∀ s, f s ≠ w) → private_index_pair_constructor w ∉ Set.range fun s => private_index_pair_constructor (f s) :=
      fun w hw ⟨s, hs⟩ => hw s (index_embedding_injective_ball_containment_transcendence hs)
    refine ⟨?_, m, hm, fun w hw hwf => ?_⟩
    · have hi := (kernel_nonzero _ i n hn).trans_lt (hqr _ (he m hm)).2.1
      simpa [Finsupp.mapDomain_of_notMem_range _ _ (hrange u hu)] using hi
    · have hvw : private_index_pair_constructor u ≠ private_index_pair_constructor w := fun h => hw (index_embedding_injective_ball_containment_transcendence h).symm
      simp [Finsupp.erase_ne hvw.symm, Finsupp.mapDomain_of_notMem_range _ _ (hrange w hwf), hvw]

private theorem exists_scaling_with_height_bound [Fintype ι] [DecidableEq ι] (house_pow_le_pow_house : division_with_coefficient_bound) (𝒟 : decomposition_data_ball_containment_transcendence ι)
    {g : ℕ} (h_lambda_decay : 𝒟.conditions g) {A : computable_with_exp_bound K fun _ : ι => 2} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 g)
    (s : Finset {l // l ∉ 𝒟.T}) : ∃ r : computable_with_exp_bound K fun _ : ι => 2,
      r ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) ∧
      (∀ a ∈ r.support, ∀ l, (l ∈ s → a (private_index_pair_constructor l.1) < (𝒟.ν l).natDegree) ∧
        (l ∉ s → a (private_index_pair_constructor l.1) ≤ g * p)) ∧
      (∏ l ∈ s, aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r ∈
        Submodule.span K (Set.range fun l => (def_witt_eval_poly p K (𝒟.rel l)).coeff 0) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, by simpa using hA, fun a ha l => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ?_⟩, by simp⟩
    have hsplit := congrArg (field_extension_degree p 1) (Finsupp.single_add_erase (private_index_pair_constructor l.1) a)
    rw [weighted_sum_additive_in_finsupp, weight_single_index_x] at hsplit
    have h₀ := finsupp_nonneg_degree_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one)
      (a.erase (private_index_pair_constructor l.1))
    have hle : (a (private_index_pair_constructor l.1) : ℝ) / p ≤ g := by linarith [mem_closed_sublevel_iff.1 hA a ha]
    rw [div_le_iff₀ hp] at hle
    exact_mod_cast hle
  | insert l s hl ih =>
    obtain ⟨r, hr, exp_nilpotent_intertiner, hmem⟩ := ih
    have hT : ∀ (w : {l // l ∉ 𝒟.T}) (t : 𝒟.T), (t : ι) ≠ w := fun w t h => w.2 (h ▸ t.2)
    obtain ⟨Q, R, hQR, hQ, hR, hRs⟩ := division_by_polynomial_in_ball house_pow_le_pow_house Subtype.val_injective l.1 (hT l)
      (h_lambda_decay.bounded l) (h_lambda_decay.pos l) hr fun m hm => (exp_nilpotent_intertiner m hm l).2 hl
    have hbound : ((g + s.card * (g * (g + 2)) : ℕ) : ℝ) + (g * (g + 2) : ℕ) =
        (g + (insert l s).card * (g * (g + 2)) : ℕ) := by
      rw [Finset.card_insert_of_notMem hl]
      push_cast
      ring
    refine ⟨R, hbound ▸ hR, fun a ha l' => ?_, ?_⟩
    · obtain ⟨hlt, m, hm, hmw⟩ := hRs a ha
      by_cases h : l' = l
      · subst h
        exact ⟨fun _ => hlt, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
      · rw [hmw l'.1 (fun h' => h (Subtype.ext h')) (hT l'), Finset.mem_insert]
        simpa [h] using exp_nilpotent_intertiner m hm l'
    · have hρ : (𝒟.ν l).eval₂ (aeval_rename_hom K Subtype.val) (X (private_index_pair_constructor l.1)) ∈
          Submodule.span K (Set.range fun l => (def_witt_eval_poly p K (𝒟.rel l)).coeff 0) :=
        Submodule.subset_span ⟨l, coeff_zero_of_rel 𝒟 l⟩
      have hlc : aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) ∈
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (g * (g + 2) : ℕ) := by
        refine norm_set_monotone_root_height_bounds_3 ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (aeval_image_in_weight_module Subtype.val_injective _) _)
        have hd : ((𝒟.ν l).leadingCoeff.totalDegree : ℝ) ≤ g :=
          by exact_mod_cast ((h_lambda_decay.bounded l).2 _).1
        have hgp := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ g * p)
        rw [mul_div_assoc', div_le_iff₀ hp]
        push_cast
        nlinarith
      rw [Finset.prod_insert hl, ← hbound]
      rw [show aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) *
          (∏ l ∈ s, aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - R =
          ((∏ l ∈ s, aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r) *
            aeval_rename_hom K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) +
          (𝒟.ν l).eval₂ (aeval_rename_hom K Subtype.val) (X (private_index_pair_constructor l.1)) * Q by linear_combination hQR]
      exact add_mem (mem_ball_mul_of_mem_ball hmem hlc)
        (submodule_ideal_ball_mono (by simp) (Submodule.mul_mem_mul hρ hQ))

private theorem lift_pointwise_leq {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * (g * (g + 2)) ≤ G' g := by
  have homogeneous_component_id : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.1.2 b)
  have tower_growth_result : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (homogeneous_component_id b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  have house_pow_le_pow_house : g + g * (g * (g + 2)) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · calc g + g * (g * (g + 2)) ≤ (g + 2) ^ 3 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g + g * (g * (g + 2)) ≤ G g := house_pow_le_pow_house.trans (hG.1.2 g)
    _ ≤ G^[98] (G g) := tower_growth_result 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem coeff_truncation_implies_submodule_approximation : fourth_implication := by
  classical
  intro _ house_pow_le_pow_house G G' hG _ ι _ _ 𝒟 g h_lambda_decay p _ K _ _ A hA
  obtain ⟨r, hr, exp_nilpotent_intertiner, hmem⟩ := exists_scaling_with_height_bound house_pow_le_pow_house 𝒟 h_lambda_decay hA Finset.univ
  refine ⟨r, fun l => (degreeOf_lt_iff (h_lambda_decay.pos l)).2 fun a ha =>
    (exp_nilpotent_intertiner a ha l).1 (Finset.mem_univ _), ?_⟩
  rw [lead_pow_product_formula]
  refine submodule_ideal_ball_mono ?_ hmem
  have hcard : (Finset.univ : Finset {l // l ∉ 𝒟.T}).card ≤ g :=
    (Fintype.card_subtype_le _).trans h_lambda_decay.card_le
  have := (Nat.add_le_add_left (Nat.mul_le_mul_right (g * (g + 2)) hcard) g).trans (lift_pointwise_leq hG g)
  exact_mod_cast this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
