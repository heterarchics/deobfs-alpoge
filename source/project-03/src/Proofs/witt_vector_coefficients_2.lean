module
public import Proofs.witt_eval_approximation

public section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ}

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem witt_vector_aeval_coeff_low_agree [Fact p.Prime] {S L : Type} [CommRing S]
    {y y' : L → WittVector p S}
    (h : ∀ l, ∀ i < 2, (y l).coeff i = (y' l).coeff i) (F : MvPolynomial L ℤ) {j : ℕ}
    (hj : j < 2) : (aeval y F).coeff j = (aeval y' F).coeff j := by
  have key : WittVector.truncate 2 (aeval y F) = WittVector.truncate 2 (aeval y' F) := by
    have hy : (fun l => WittVector.truncate 2 (y l)) = fun l => WittVector.truncate 2 (y' l) :=
      funext fun l => TruncatedWittVector.ext fun i => by
        simpa only [WittVector.coeff_truncate] using h l i i.2
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, ring_hom_commutes_with_aeval_gaussian_theta_transformations, hy]
  simpa only [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨j, hj⟩ : Fin 2)) key

private theorem frobenius_binomial_identity [hp : Fact p.Prime] {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have log_height_bound_2 : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast hp.out.dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl log_height_bound_2, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem prime_nonzero_in_mv_polynomial [hp : Fact p.Prime] {σ : Type} : (p : MvPolynomial σ ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_vector_add_coeff_one_ball_containment_transcendence_3 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (prime_nonzero_in_mv_polynomial (p := p))
    rw [mul_add, frobenius_binomial_identity]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

private theorem witt_vector_mul_coeff_one_ball_containment_transcendence_3 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a * b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + a.coeff 1 * b.coeff 0 ^ p +
      p * (a.coeff 1 * b.coeff 1) := by
  have h : WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * (X (0, 1) * X (1, 1)) := by
    have hW := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittMul p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittMul_zero, map_natCast] at hW
    apply mul_left_cancel₀ (prime_nonzero_in_mv_polynomial (p := p))
    linear_combination hW
  rw [WittVector.mul_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section degrees
variable {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private theorem valuation_filter_mul {a b : computable_with_exp_bound K dep} {g g' : ℝ} (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g)
    (hb : b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g') : a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g + g') := by
  classical
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at ha hb ⊢
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hm)
  have hx' : field_extension_degree p ω x ≤ g := ha hx
  have hy' : field_extension_degree p ω y ≤ g' := hb hy
  change field_extension_degree p ω (x + y) ≤ g + g'
  rw [field_extension_degree, map_add]
  exact add_le_add hx' hy'

private theorem constant_norm_zero (c : K) {g : ℝ} (hg : 0 ≤ g) : C c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g := by
  classical
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra h
    exact mem_support_iff.1 hm (by rw [coeff_C, ite_eq_right_iff.2 fun h' => (h h'.symm).elim])
  subst hm0
  change field_extension_degree p ω 0 ≤ g
  rwa [field_extension_degree, map_zero]

private theorem variable_in_valuation_set (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω v.1.1 * monomial_weight p v) := by
  classical
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff, support_X]
  intro m hm
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
  subst hm
  change field_extension_degree p ω _ ≤ _
  simp [field_extension_degree, Finsupp.weight_apply]

private theorem norm_ball_power {a : computable_with_exp_bound K dep} {g : ℝ} (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g) (k : ℕ) :
    a ^ k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (k * g) := by
  induction k with
  | zero => simpa using constant_norm_zero (p := p) (dep := dep) (ω := ω) (1 : K) le_rfl
  | succ k ih =>
    rw [pow_succ]
    convert valuation_filter_mul ih ha using 2
    push_cast
    ring

private def witt_filtration_level (ω : ι → ℝ) (g : ℝ) (a : WittVector p (computable_with_exp_bound K dep)) : Prop :=
  a.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g / p) ∧ a.coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω g

private theorem witt_filtration_level.mono {g g' : ℝ} {a : WittVector p (computable_with_exp_bound K dep)}
    (ha : witt_filtration_level ω g a) (h : g ≤ g') : witt_filtration_level ω g' a := by
  have hmono : ∀ {c c' : ℝ}, c ≤ c' → weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c' := fun hc =>
    restrictSupport_mono _ fun m hm => le_trans hm hc
  exact ⟨hmono (div_le_div_of_nonneg_right h (Nat.cast_nonneg p)) ha.1, hmono h ha.2⟩

variable [hp : Fact p.Prime]

private theorem witt_filtration_level_zero (g : ℝ) :
    witt_filtration_level ω g (0 : WittVector p (computable_with_exp_bound K dep)) := by
  simp [witt_filtration_level, WittVector.zero_coeff]

private theorem witt_filtration_level.add {g : ℝ} {a b : WittVector p (computable_with_exp_bound K dep)}
    (ha : witt_filtration_level ω g a) (hb : witt_filtration_level ω g b) : witt_filtration_level ω g (a + b) := by
  refine ⟨by simpa [WittVector.add_coeff_zero] using add_mem ha.1 hb.1, ?_⟩
  rw [witt_vector_add_coeff_one_ball_containment_transcendence_3]
  refine add_mem (add_mem ha.2 hb.2) (Submodule.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ico] at hi
  rw [← zsmul_eq_mul]
  refine Submodule.smul_of_tower_mem _ _ ?_
  convert valuation_filter_mul (norm_ball_power ha.1 i) (norm_ball_power hb.1 (p - i)) using 2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le, mul_div_cancel₀ _ hp0]

private theorem witt_filtration_level.mul {g g' : ℝ} {a b : WittVector p (computable_with_exp_bound K dep)}
    (ha : witt_filtration_level ω g a) (hb : witt_filtration_level ω g' b) :
    witt_filtration_level ω (g + g') (a * b) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have house_pow_le_pow_house : ∀ {c : ℝ} {x : computable_with_exp_bound K dep}, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c / p) → x ^ p ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω c :=
    fun hx => by simpa [mul_div_cancel₀ _ hp0] using norm_ball_power hx p
  refine ⟨by simpa [WittVector.mul_coeff_zero, add_div] using valuation_filter_mul ha.1 hb.1, ?_⟩
  rw [witt_vector_mul_coeff_one_ball_containment_transcendence_3, ← nsmul_eq_mul]
  exact add_mem (add_mem (valuation_filter_mul (house_pow_le_pow_house ha.1) hb.2) (valuation_filter_mul ha.2 (house_pow_le_pow_house hb.1)))
    (Submodule.smul_of_tower_mem _ _ (valuation_filter_mul ha.2 hb.2))

private theorem witt_vector_integer_valuation (c : ℤ) :
    witt_filtration_level ω 0 (c : WittVector p (computable_with_exp_bound K dep)) := by
  have hc : ∀ j, (c : WittVector p (computable_with_exp_bound K dep)).coeff j = C ((c : WittVector p K).coeff j) := by
    intro j
    rw [← map_intCast (WittVector.map (p := p) (algebraMap K (computable_with_exp_bound K dep))), WittVector.map_coeff,
      algebraMap_eq]
  rw [witt_filtration_level, hc, hc, zero_div]
  exact ⟨constant_norm_zero _ le_rfl, constant_norm_zero _ le_rfl⟩

private theorem witt_filtration_level.pow {g : ℝ} {a : WittVector p (computable_with_exp_bound K dep)}
    (ha : witt_filtration_level ω g a) (k : ℕ) : witt_filtration_level ω (k * g) (a ^ k) := by
  induction k with
  | zero => simpa using witt_vector_integer_valuation (p := p) (ω := ω) (dep := dep) 1
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul ha using 2
    push_cast
    ring

private theorem witt_vector_valuation_finset_prod {α : Type} (s : Finset α) (g : α → ℝ)
    (a : α → WittVector p (computable_with_exp_bound K dep)) (h : ∀ i ∈ s, witt_filtration_level ω (g i) (a i)) :
    witt_filtration_level ω (∑ i ∈ s, g i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_vector_integer_valuation (p := p) (ω := ω) (dep := dep) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

variable {K ι : Type} [Field K]

private theorem witt_vector_X_coeff (l : ι) {j : ℕ} (hj : j < 2) :
    (teichm_ller_lift p (fun _ : ι => 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]

variable [hp : Fact p.Prime]

private theorem witt_polynomial_valuation (τ : ι → ℝ) (l : ι) :
    witt_filtration_level τ (τ l) (teichm_ller_lift p (fun _ : ι => 2) K l) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · rw [witt_vector_X_coeff l (j := 0) (by norm_num)]
    convert variable_in_valuation_set (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 0), by norm_num⟩
      using 2
    simp [monomial_weight]
    field_simp
  · rw [witt_vector_X_coeff l (j := 1) (by norm_num)]
    convert variable_in_valuation_set (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 1), by norm_num⟩
      using 2
    simp [monomial_weight, hp0]

private theorem mv_poly_support_weighted_sum_bound (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t) (hτ : ∀ l, τ l ≤ t)
    (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) {m : ι →₀ ℕ} (hm : m ∈ f.support) :
    ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ c * t :=
  calc ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ ∑ l ∈ m.support, (m l : ℝ) * t :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
    _ = (m.degree : ℝ) * t := by rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ c * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree hm).trans hc) ht

private theorem mv_poly_eval_valuation_bound (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hτ : ∀ l, τ l ≤ t) (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) :
    witt_filtration_level τ (c * t) (def_witt_eval_poly p K f) := by
  classical
  have key : ∀ m ∈ f.support, witt_filtration_level τ (c * t)
      (aeval (teichm_ller_lift p (fun _ : ι => 2) K) (monomial m (f.coeff m))) := by
    intro m hm
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    refine ((witt_vector_integer_valuation _).mul (witt_vector_valuation_finset_prod m.support _ _
      fun l _ => (witt_polynomial_valuation τ l).pow (m l))).mono ?_
    rw [zero_add]
    exact mv_poly_support_weighted_sum_bound τ ht hτ f hc hm
  have hf : def_witt_eval_poly p K f =
      ∑ m ∈ f.support, aeval (teichm_ller_lift p (fun _ : ι => 2) K) (monomial m (f.coeff m)) := by
    conv_lhs => rw [def_witt_eval_poly, as_sum f]
    exact map_sum _ _ _
  rw [hf]
  exact Finset.sum_induction _ _ (fun _ _ => witt_filtration_level.add) (witt_filtration_level_zero _) key

theorem main_result_placeholder_ball_containment_transcendence_3 : coeff_truncation_and_eval_property := by
  intro p _ K ι _ _ f
  refine ⟨fun c τ t hc ht hτ => mv_poly_eval_valuation_bound τ ht hτ f hc, ?_,
    fun S _ _ x j hj => ?_⟩
  · have hf := ring_hom_commutes_with_aeval_gaussian_theta_transformations (frobenius (computable_with_exp_bound K fun _ : ι => 2) p)
      (fun l => (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0) f
    have h0 := ring_hom_commutes_with_aeval_gaussian_theta_transformations (WittVector.constantCoeff (p := p) (R := computable_with_exp_bound K fun _ : ι => 2))
      (teichm_ller_lift p (fun _ : ι => 2) K) f
    simp only [frobenius_def, WittVector.constantCoeff_apply] at hf h0
    rw [def_witt_coeff_power, def_witt_eval_poly, h0, hf, map_stab, ← algebraMap_int_eq, aeval_map_algebraMap]
    rw [show p ^ (2 - 1) = p by norm_num]
    congr 1
  · calc ev K (fun _ : ι => 2) x ((def_witt_eval_poly p K f).coeff j)
        = (WittVector.map (ev K (fun _ : ι => 2) x).toRingHom (def_witt_eval_poly p K f)).coeff j :=
          (WittVector.map_coeff _ _ _).symm
      _ = (aeval (fun l => WittVector.map (ev K (fun _ : ι => 2) x).toRingHom
            (teichm_ller_lift p (fun _ : ι => 2) K l)) f).coeff j := by rw [def_witt_eval_poly, ring_hom_commutes_with_aeval_gaussian_theta_transformations]
      _ = (aeval x f).coeff j := witt_vector_aeval_coeff_low_agree (fun l i hi => by
            rw [WittVector.map_coeff, witt_vector_X_coeff l hi]
            exact aeval_X (R := K) _ _) f hj

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
