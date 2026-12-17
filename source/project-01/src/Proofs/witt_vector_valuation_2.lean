import Proofs.witt_vector_filtration_13
import Proofs.wit_vector_lifting
import Proofs.witt_coefficient_filter_bound
import Proofs.weighted_degree_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)

def witt_vector_polynomial_def {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma jacobian_det_witt_poly {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (witt_vector_polynomial_def (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (witt_vector_polynomial_def (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, witt_vector_polynomial_def, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem witt_poly_resultant_constant_coefficient {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_polynomial_def (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold witt_jacobian_determinant_constant_coeff
  rw [jacobian_det_witt_poly, map_pow, map_C]
  simp


section w_section_2
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def weight_bounded_add_subgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def weight_valuation_def : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ R) where
  F := weight_bounded_add_subgroup w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma weight_valuation_monotone : Monotone (weight_valuation_def (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma weight_gap_implies_zero {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ weighted_degree_filtration.weighted_degree_le_add_subgroup w N)
    (h2 : P ∈ weight_bounded_add_subgroup w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end w_section_2

private lemma valuation_product_bound_witt_vector_valuation_filtration_3 {A α : Type} [CommRing A] (Ψ : step_function_structure_entropy_decomposition_determinant A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (weighted_degree_filtration.pow_preserves_graded_component Ψ (hf i) (c i)) ih

private lemma valuation_nested_monomial_bound {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : step_function_structure_entropy_decomposition_determinant A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (valuation_product_bound_witt_vector_valuation_filtration_3 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (valuation_product_bound_witt_vector_valuation_filtration_3 Ψ u (fun _ => s) hu c)

private def split_polynomial_by_keep {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma split_polynomial_complement {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) :
    R = split_polynomial_by_keep keep R + split_polynomial_by_keep (fun b c => ¬ keep b c) R := by
  unfold split_polynomial_by_keep
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma eval_split_polynomial_in_filter {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : step_function_structure_entropy_decomposition_determinant A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (split_polynomial_by_keep keep R) ∈ Ψ.F X := by
  unfold split_polynomial_by_keep
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (valuation_nested_monomial_bound Ψ hK u g s ω hu hg b c _)

private lemma witt_vector_trivial_filter {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : step_function_structure_entropy_decomposition_determinant A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : witt_coefficient_filter_condition p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (witt_coefficient_filter_condition.zero_2 : witt_coefficient_filter_condition p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma witt_vector_derivative_preserves_filter {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : step_function_structure_entropy_decomposition_determinant A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, witt_coefficient_filter_condition p Ψ 0 γ m (y i))
    (i : Fin n) : witt_coefficient_filter_condition p Ψ 0 γ m (witt_eval_hom_witt_vector_polynomial_idioms p K y (witt_vector_polynomial_def hn a i)) := by
  unfold witt_vector_polynomial_def
  split_ifs
  · simpa [witt_eval_hom_witt_vector_polynomial_idioms] using hy i
  · have h1 := (witt_vector_trivial_filter Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (witt_vector_trivial_filter Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [witt_eval_hom_witt_vector_polynomial_idioms, sub_eq_add_neg] using h1.add hΨ (h2.int_neg_primrec hΨ)

private lemma coeff_of_witt_polynomial_X {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma ev_teichmuller_id {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1)
      (teichm_ller_lift p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (teichm_ller_lift p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => coeff_of_witt_polynomial_X m v.1.1 v.2
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma map_commutes_with_witt_polynomial_eval {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (witt_eval_hom_witt_vector_polynomial_idioms p K y P) =
      witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma coeff_eq_of_witt_vector_coeff_eq {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (witt_eval_hom_witt_vector_polynomial_idioms p K y P).coeff j = (witt_eval_hom_witt_vector_polynomial_idioms p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have h_eval_pair : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (h_eval_pair ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma constant_coeff_of_witt_poly_eval {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_eval_hom_witt_vector_polynomial_idioms, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X]

private lemma eval_witt_frobenius_expansion {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n M) (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * degree_weight_witt_verschiebung_filtration p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : valuation_weight_filtration.mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w q) :
    eval₂ (aeval x₀).toRingHom g (auxiliary_weighted_sum_operator p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (weight_exponent p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold auxiliary_weighted_sum_operator
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have eta_bound : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * degree_weight_witt_verschiebung_filtration p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, eta_bound]
  have H_product_rule : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * degree_weight_witt_verschiebung_filtration p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have house_pow_le_pow_house : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [H_product_rule, ← house_pow_le_pow_house]
  ring

private lemma weight_of_p_power_function {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : spanning_communicator_condition fun _ : ι => m + 1) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, iterated_power_tower_bounded_height_finiteness p a l := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma variable_in_weighted_degree_set {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ weight_bounded_add_subgroup w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma constant_in_weighted_degree_set {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ weight_bounded_add_subgroup w 0 := by
  intro b hb
  simp

private lemma sum_weight_p_power_identity {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (weight_exponent p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [weight_exponent]

private lemma slice_weight_explicit_formula {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (weight_exponent p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [weight_exponent]
  split_ifs <;> simp

theorem p_adic_coefficient_support_bound (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : valuation_ring_structure p (Fin n) A) (v : Fin n × Fin m),
      (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j =>
          pderiv j (witt_vector_polynomial_def hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * degree_weight_witt_verschiebung_filtration p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (witt_eval_hom_witt_vector_polynomial_idioms p K x (witt_vector_polynomial_def hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n m)
    (h_const_apply : ∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ m) (hw : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w q)
    (h_homogeneous_in_set : ∀ b, (∃ i, Finsupp.weight (weight_exponent p i) b < L * p ^ m) →
      (auxiliary_weighted_sum_operator p K D w (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_polynomial_def hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (edge_point p m (teichm_ller_lift p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (frobenius_lift_polynomial p K e m D q)).support,
      iterated_power_tower_bounded_height_finiteness p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := witt_vector_polynomial_def (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := auxiliary_weighted_sum_operator p K D w (witt_jacobian_determinant_constant_coeff (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := frobenius_lift_polynomial p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : valuation_ring_structure p ι A),
      algebraMap K A c ^ (2 * w) * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (witt_jacobian_determinant_constant_coeff (p := p) f) =
        algebraMap K A c := by
      rw [hf, witt_poly_resultant_constant_coefficient, aeval_C]
      rfl
    have det_bound_divisibility : (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← constant_coeff_of_witt_poly_eval]
      exact hΔ
    rw [hR, eval_witt_frobenius_expansion D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← det_bound_divisibility]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold frobenius_lift_polynomial
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_aeval_eq_15 : ∀ P : MvPolynomial (Fin n) K,
        entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => embed_index_gaussian_theta_transformations m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_rename]
      rfl
    have h0 : ∀ i, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) y
        (X (embed_index_gaussian_theta_transformations m i)) = (y i).coeff 0 := fun i => by
      rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) y
        (X (successor_index_embedding m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, h_aeval_eq_15]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set filtered_roots := split_polynomial_by_keep (fun b c' => μ b c' ≤ N) R with h_eventually_bound
  set split_poly_by_keep := split_polynomial_by_keep (fun b c' => ¬ μ b c' ≤ N) R with h_split_poly
  have hsplit : R = filtered_roots + split_poly_by_keep := split_polynomial_complement _ R
  set U := teichm_ller_lift p (fun _ : ι => m + 1) K with hU
  set ω : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → local_chart_data_theta_series_lie_algebra K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → local_chart_data_theta_series_lie_algebra K (m + 1) ι :=
    fun v => (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have b_in_k0 : ∀ i, witt_coefficient_filter_condition p (weighted_degree_filtration.valuation_ideal_filter ω) 0 1 m (U (e.symm i)) ∧
      witt_coefficient_filter_condition p (weight_valuation_def ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, coeff_of_witt_polynomial_X m _ (by omega)]
    · exact weighted_degree_filtration.monotone_weight_function ω (le_of_eq (by simp [hω]))
        (weighted_degree_filtration.variable_in_weight_of_var (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact weight_valuation_monotone ω (le_of_eq (by simp [hω]))
        (variable_in_weighted_degree_set (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have witt_coeff_cond : ∀ i, witt_coefficient_filter_condition p (weighted_degree_filtration.valuation_ideal_filter ω) 0 1 m
      (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => U (e.symm i)) (f i)) := fun i =>
    witt_vector_derivative_preserves_filter _ (weighted_degree_filtration.monotone_weight_function ω) hn _ 1 _ (fun i => (b_in_k0 i).1) i
  have h_witt_filter : ∀ i, witt_coefficient_filter_condition p (weight_valuation_def ω) 0 (-1) m
      (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => U (e.symm i)) (f i)) := fun i =>
    witt_vector_derivative_preserves_filter _ (weight_valuation_monotone ω) hn _ (-1) _ (fun i => (b_in_k0 i).2) i
  have hg1 : ∀ v, g v ∈ (weighted_degree_filtration.valuation_ideal_filter (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using witt_coeff_cond v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (weight_valuation_def (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_witt_filter v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (weighted_degree_filtration.valuation_ideal_filter (R := K) ω).F 1 := fun i => by
    simpa using (b_in_k0 i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (weight_valuation_def (R := K) ω).F (-1) := fun i => by
    simpa using (b_in_k0 i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (local_chart_data_theta_series_lie_algebra K (m + 1) ι) k ∈ (weighted_degree_filtration.valuation_ideal_filter (R := K) ω).F 0 :=
    fun k => weighted_degree_filtration.constant_in_weight_zero_weighted_degree_filtration_2 ω k
  have hK2 : ∀ k : K, algebraMap K (local_chart_data_theta_series_lie_algebra K (m + 1) ι) k ∈ (weight_valuation_def (R := K) ω).F 0 :=
    fun k => constant_in_weighted_degree_set ω k
  have h_sign_map : Q ∈ weighted_degree_filtration.weighted_degree_le_add_subgroup (R := K) ω N := by
    intro b hb
    have h1 := coefficient_degree_bound_theorem p K ι n e m D q hq h_const_apply b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, weight_of_p_power_function]
      calc ∑ l, iterated_power_tower_bounded_height_finiteness p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have r_nonneg : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, ev_teichmuller_id]
  have hle : eval₂ (aeval u).toRingHom g filtered_roots ∈ (weighted_degree_filtration.valuation_ideal_filter (R := K) ω).F N :=
    eval_split_polynomial_in_filter _ (weighted_degree_filtration.monotone_weight_function ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have h_eval_mem_2 : eval₂ (aeval u).toRingHom g split_poly_by_keep ∈ (weighted_degree_filtration.valuation_ideal_filter (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g split_poly_by_keep =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g filtered_roots := by
      rw [← r_nonneg, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (weighted_degree_filtration.valuation_ideal_filter (R := K) ω).mul (hK1 (c ^ (2 * w))) h_sign_map
    rw [zero_add, map_pow] at this
    exact this
  have eval_in_valuation : eval₂ (aeval u).toRingHom g split_poly_by_keep ∈ (weight_valuation_def (R := K) ω).F (-(N + 1)) := by
    refine eval_split_polynomial_in_filter _ (weight_valuation_monotone ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have eval_zero_3 : eval₂ (aeval u).toRingHom g split_poly_by_keep = 0 := weight_gap_implies_zero ω h_eval_mem_2 eval_in_valuation
  set P : valuation_ring_structure p ι (computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) ι))) l k) *
        teichm_ller_lift p (fun _ : Unit => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) ι) k with hP
  set τ := entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have h_edge : edge_point p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set witt_vec_eq_test : Fin n → computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with h_coeff_zero_3
  set local_def : Fin n × Fin m → computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with h_coeff_eq_8
  have h_mem_pair_2 : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) witt_vec_eq_test).toRingHom local_def X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval witt_vec_eq_test P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((teichm_ller_lift p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [coeff_of_witt_polynomial_X m _ (Nat.succ_pos m)]
      exact h_mem_pair_2 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, map_commutes_with_witt_polynomial_eval τ]
      refine coeff_eq_of_witt_vector_coeff_eq m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, coeff_of_witt_polynomial_X m _ (by omega)]
      exact h_mem_pair_2 _
  have h_eval_zero_21 : eval₂ (aeval (R := K) witt_vec_eq_test).toRingHom local_def split_poly_by_keep = 0 := by rw [← hcomp, eval_zero_3, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) witt_vec_eq_test).toRingHom local_def filtered_roots := by
    rw [key _ P, hsplit, eval₂_add, h_eval_zero_21, add_zero]
  set h_tree_pullback : tree_node_tree_pullback_submodule (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with h_val_def
  set Ψ := weighted_degree_filtration.valuation_ideal_filter (R := local_chart_data_theta_series_lie_algebra K (m + 1) ι) h_tree_pullback with hΨ
  have h_psi_prop : Monotone Ψ.F := weighted_degree_filtration.monotone_weight_function h_tree_pullback
  have hPb : ∀ l, witt_coefficient_filter_condition p Ψ 0 1 m (P l) := by
    intro l
    refine witt_coefficient_filter_condition.add h_psi_prop (fun j _ => ?_) (witt_coefficient_filter_condition.G_sum h_psi_prop fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact h_psi_prop (by positivity) (weighted_degree_filtration.constant_in_weight_zero_weighted_degree_filtration_2 h_tree_pullback _)
    · have h1 : witt_coefficient_filter_condition p Ψ 0 1 m (teichm_ller_lift p (fun _ : Unit => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) ι) k) := by
        intro j hj
        rw [coeff_of_witt_polynomial_X m _ (show j < m + 1 by omega)]
        exact h_psi_prop (le_of_eq (by simp [h_val_def]))
          (weighted_degree_filtration.variable_in_weight_of_var h_tree_pullback ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (witt_vector_trivial_filter Ψ h_psi_prop m (a l)).mul h_psi_prop h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have h_in_fiber : ∀ i, witt_vec_eq_test i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have h_algebra_map : ∀ k : K, algebraMap K (computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact weighted_degree_filtration.constant_in_weight_zero_weighted_degree_filtration_2 h_tree_pullback _
  have h_in_f_image : ∀ v, local_def v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with ratio_le_sum_cross
    · have h : witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [ratio_le_sum_cross, hf]
        simp [witt_vector_polynomial_def, witt_eval_hom_witt_vector_polynomial_idioms, hz]
      change (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [witt_vector_polynomial_def, ← hz, ratio_le_sum_cross, ite_false, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (witt_eval_hom_witt_vector_polynomial_idioms p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact weighted_degree_filtration.constant_in_weight_zero_weighted_degree_filtration_2 h_tree_pullback _
  have hbound : eval₂ (aeval (R := K) witt_vec_eq_test).toRingHom local_def filtered_roots ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine eval_split_polynomial_in_filter Ψ h_psi_prop h_algebra_map witt_vec_eq_test local_def 1 _ h_in_fiber h_in_f_image _ R _ fun b hb c' _ hk => ?_
    have cubic_diophantine_bound_for_helper_fn : ∀ i, L * p ^ m ≤ Finsupp.weight (weight_exponent p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (h_homogeneous_in_set b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (weight_exponent p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (weight_exponent p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => cubic_diophantine_bound_for_helper_fn i
    have hsum' : (Finsupp.weight (weight_exponent p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (weight_exponent p i) b : ℤ) := by exact_mod_cast hsum
    rw [← slice_weight_explicit_formula]
    rw [hμ] at hk
    simp only at hk
    rw [← sum_weight_p_power_identity] at hk
    linarith
  intro I hI
  rw [h_edge] at hI
  have kernel_nonzero : (eval₂ (aeval (R := K) witt_vec_eq_test).toRingHom local_def filtered_roots).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (local_chart_data_theta_series_lie_algebra K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 kernel_nonzero)
  have index_bound_double_sum_2 : Finsupp.weight h_tree_pullback I = iterated_power_tower_bounded_height_finiteness p I () := by
    rw [h_val_def, weight_of_p_power_function]
    simp
  rw [index_bound_double_sum_2, hN] at hmem
  push_cast at hmem ⊢
  linarith

end bounded_height_framework_2.witt_vector_valuation_filtration
