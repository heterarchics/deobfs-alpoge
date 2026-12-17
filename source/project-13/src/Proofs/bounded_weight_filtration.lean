import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_teichmuller_lift

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.weighted_degree_ideal
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_frobenius_filtration

def monomial_p_weight (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : grid_index_type dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a

def bounded_p_weight_set (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (computable_with_exp_bound K dep) :=
  {x | ∀ a ∈ x.support, (monomial_p_weight p a : ℤ) ≤ γ}

lemma weight_bounded_mul_closed {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : computable_with_exp_bound K dep} (hx : x ∈ bounded_p_weight_set p dep K γ) (hy : y ∈ bounded_p_weight_set p dep K δ) :
    x * y ∈ bounded_p_weight_set p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold monomial_p_weight at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma weight_bounded_monotone {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : computable_with_exp_bound K dep} (hx : x ∈ bounded_p_weight_set p dep K γ) (h : γ ≤ δ) : x ∈ bounded_p_weight_set p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma variable_in_weight_bounded {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : tree_node_tree_pullback_submodule dep) :
    X v ∈ bounded_p_weight_set p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [monomial_p_weight, Finsupp.weight_apply, Finsupp.sum_single_index]

def graded_ideal_generator (p m : ℕ) (ζ μ K : Type) [Field K] :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (computable_with_exp_bound K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ bounded_p_weight_set p (fun _ : ζ => m + 1) K (γ + monomial_p_weight p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [monomial_p_weight]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := weight_bounded_mul_closed (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : monomial_p_weight p b = monomial_p_weight p b₁ + monomial_p_weight p b₂ := by rw [← hb]; unfold monomial_p_weight; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma filtration_F_is_monotone (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (graded_ideal_generator p m ζ μ K).F :=
  fun _ _ h _ hP b => weight_bounded_monotone (hP b) (by linarith)

lemma constant_map_preserves_filtration {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : computable_with_exp_bound K fun _ : ζ => m + 1} (hc : c ∈ bounded_p_weight_set p _ K γ) :
    (C c : computable_with_exp_bound _ fun _ : μ => m + 1) ∈ (graded_ideal_generator p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [monomial_p_weight] using hc a ha
  · simp at ha

lemma variable_in_negative_filtration_witt_frobenius_filtration {p m : ℕ} {ζ μ K : Type} [Field K] (v : tree_node_tree_pullback_submodule fun _ : μ => m + 1) :
    (X v : computable_with_exp_bound (computable_with_exp_bound K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (graded_ideal_generator p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [monomial_p_weight, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma ghost_coeff_scaled_monomial {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p m ζ μ K) (-1) m (teichm_ller_lift p (fun _ : μ => m + 1) (computable_with_exp_bound K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := variable_in_negative_filtration_witt_frobenius_filtration (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : tree_node_tree_pullback_submodule fun _ : μ => m + 1)
  simpa using this

lemma filtered_ring_pow_mem {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma filtered_ring_prod_mem {S α : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma coeff_j_in_p_pow_ball {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (teichm_ller_lift p (fun _ : ζ => m + 1) K v).coeff j ∈ bounded_p_weight_set p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := variable_in_weight_bounded (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma times_p_eq_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : grid_index_type fun _ : ζ => m + 1) :
    degree_2 p 1 a * (p : ℝ) ^ m = monomial_p_weight p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, monomial_p_weight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [monomial_weight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma finsupp_weight_eq {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : grid_index_type dep) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (monomial_p_weight p a : ℤ) := by
  simp only [monomial_p_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def monomial_single_variable (m : ℕ) {μ : Type} (o : μ) : tree_node_tree_pullback_submodule fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def variable_X_at_index (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : computable_with_exp_bound S fun _ : μ => m + 1 :=
  X (monomial_single_variable m o)

lemma witt_poly_coeff_zero_is_X {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (teichm_ller_lift p (fun _ : μ => m + 1) S o).coeff 0 = variable_X_at_index m o := by
  simp [teichm_ller_lift, WittVector.coeff_mk, variable_X_at_index, monomial_single_variable]

def geometric_series_poly_witt_frobenius_filtration (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    computable_with_exp_bound S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-variable_X_at_index m o) ^ i

def teichmuller_lift_polynomial (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    tree_lift_data p (Option ι ⊕ ι) (computable_with_exp_bound S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * teichm_ller_lift p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (geometric_series_poly_witt_frobenius_filtration m b (t l) (some l))

lemma teichmuller_of_zero_or_one {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma teichmuller_poly_map_compat (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    tree_lift_data.map (MvPolynomial.map f) (teichmuller_lift_polynomial p m b δ u u' t) =
      teichmuller_lift_polynomial p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [tree_lift_data.map, teichmuller_lift_polynomial, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      map_frobenius_compat]
  · simp only [tree_lift_data.map, teichmuller_lift_polynomial, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      map_frobenius_compat]
  · simp only [tree_lift_data.map, teichmuller_lift_polynomial, Sum.elim_inr, WittVector.map_teichmuller, geometric_series_poly_witt_frobenius_filtration,
      variable_X_at_index, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma ev_congruence_mod_ideal {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) u v) (hu' : ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : computable_with_exp_bound K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (teichmuller_lift_polynomial p m b δ u u' t) R = ev K _ (teichmuller_lift_polynomial p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← equiv_iff_truncate_eq]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply weighted_degree_ideal.ev_congr_of_coeff_eq
  rintro ((_ | l) | l)
  · rw [equiv_iff_truncate_eq]
    simp only [teichmuller_lift_polynomial, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [equiv_iff_truncate_eq]
    simp only [teichmuller_lift_polynomial, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma constant_in_ideal_witt_frobenius_filtration {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : computable_with_exp_bound K dep) ∈ bounded_p_weight_set p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [monomial_p_weight] using hγ
  · exact absurd rfl ha

lemma witt_map_coeff_condition {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (computable_with_exp_bound K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ bounded_p_weight_set p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := constant_map_preserves_filtration (μ := μ) (ha j hj)
  simpa using this

lemma X_in_filter_F_zero {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (variable_X_at_index m o : computable_with_exp_bound (computable_with_exp_bound K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (graded_ideal_generator p m ζ μ K).F 0 :=
  filtration_F_is_monotone p m ζ μ K (by norm_num) (variable_in_negative_filtration_witt_frobenius_filtration (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : μ => m + 1))

def product_times_evaluation (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : computable_with_exp_bound K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : computable_with_exp_bound S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + variable_X_at_index m (some l)) ^ (D * p ^ m)) * ev K _ (teichmuller_lift_polynomial p m b δ u u' t) R

def witt_poly_extended_index (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    tree_lift_data p ((Option ι ⊕ ι) ⊕ Option ι × κ) (computable_with_exp_bound K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  teichm_ller_lift p _ K

lemma coeff_membership_in_restricted {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : computable_with_exp_bound K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : grid_index_type fun _ : Option ι => m + 1)
    (left_kernel_of_one_minus_eps : monomial_p_weight p J < (θ + 1) * p ^ m) :
    (product_times_evaluation p m b δ D R (witt_poly_extended_index p m K ι κ (.inl (.inl none)))
      (fun l => witt_poly_extended_index p m K ι κ (.inl (.inl (some l))))
      (fun l => (witt_poly_extended_index p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := witt_poly_extended_index p m K ι κ with huniv
  have hΦ := filtration_F_is_monotone p m ζ (Option ι) K
  set Φ := graded_ideal_generator p m ζ (Option ι) K with mobius_periodicity_diff
  have hu1 : ∀ v : ζ, valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.map C (univ v)) := fun v =>
    witt_map_coeff_condition _ 1 fun j hj => by
      have := coeff_j_in_p_pow_ball (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, valuation_weight_filtration.coeff_in_filter_scaled Φ 2 m (WittVector.map C (univ v)) := fun v =>
    witt_map_coeff_condition _ 2 fun j hj => weight_bounded_monotone (p := p) (x := (univ v).coeff j)
      (coeff_j_in_p_pow_ball (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (teichmuller_lift_polynomial p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [teichmuller_lift_polynomial, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [teichmuller_of_zero_or_one hδ, ← map_natCast (C : computable_with_exp_bound K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : computable_with_exp_bound K fun _ : ζ => m + 1)) ∈ bounded_p_weight_set p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* computable_with_exp_bound K fun _ : ζ => m + 1)]
        exact constant_in_ideal_witt_frobenius_filtration _ (by norm_num)
      have h := (valuation_weight_filtration.coeff_in_filter_scaled.norm_bound_teichmuller (m := m) (p := p) (constant_map_preserves_filtration (μ := Option ι) hc)).mul
        (ghost_coeff_scaled_monomial (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [teichmuller_lift_polynomial, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (ghost_coeff_scaled_monomial (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [teichmuller_lift_polynomial, Sum.elim_inr]
      refine valuation_weight_filtration.coeff_in_filter_scaled.norm_bound_teichmuller ?_
      have height_of_finite_family_nonneg : (univ (.inl (.inr l))).coeff 0 ∈ bounded_p_weight_set p (fun _ : ζ => m + 1) K 1 := by
        have := coeff_j_in_p_pow_ball (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := constant_map_preserves_filtration height_of_finite_family_nonneg
      have hs : ∑ i ∈ Finset.range (b + 1), (-variable_X_at_index m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => filtered_ring_pow_mem _ (AddSubgroup.neg_mem _ (X_in_filter_F_zero _)) i
      simpa [geometric_series_poly_witt_frobenius_filtration] using Φ.mul ht hs
  have hG : ev K _ (teichmuller_lift_polynomial p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine constant_map_preserves_filtration (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [monomial_p_weight]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsupp_weight_eq]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := times_p_eq_weight (p := p) a
      have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (monomial_p_weight p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 pm_intertwining.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + variable_X_at_index m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    filtered_ring_prod_mem _ _ _ fun l _ => filtered_ring_pow_mem _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (X_in_filter_F_zero _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := times_p_eq_weight (p := p) a
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change degree_2 p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have h_coeff_eq_4 : (monomial_p_weight p a : ℝ) ≤ k * (p : ℝ) ^ m + monomial_p_weight p J := by exact_mod_cast h1
  have hJ' : (monomial_p_weight p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast left_kernel_of_one_minus_eps.le
  have : degree_2 p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this pm_intertwining

lemma witt_degree_bound {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : grid_index_type fun _ : μ => m + 1) : monomial_p_weight p J ≤ index p m Γ J := by
  unfold monomial_p_weight index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have boolean_component_weight := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at boolean_component_weight; omega

lemma index_add_single {p : ℕ} {m Γ : ℕ} {ι : Type} (J : grid_index_type fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (monomial_single_variable m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [monomial_single_variable, mul_comm]

lemma power_preserves_valuation (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ witt_vector_weight_submodule p K n w d) (e : ℕ) : a ^ e ∈ witt_vector_weight_submodule p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := sl_condition p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma integers_in_valuation_set (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ witt_vector_weight_submodule p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := sl_condition p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma witt_coeff_power_in_ideal (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ witt_vector_weight_submodule p K (m + 1) w c := by
  have h := power_preserves_valuation sl_condition (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end witt_frobenius_filtration

end bounded_height_framework.witt_vector_valuation_filtration
