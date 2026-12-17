module
public import Proofs.auxiliary_data_specialization
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem eval_commutes_ring_hom (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mv_eval_with_integer_and_ring_vars c x F) = mv_eval_with_integer_and_ring_vars c (fun v => φ (x v)) F := by
  simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem poly_eval_commutes_ring_hom (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (eval_mod_p c x Θ a) = eval_mod_p c (fun v => φ (x v)) (φ Θ) a := by
  simp only [eval_mod_p]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => eval_commutes_ring_hom φ c x F

variable {s : ℕ} {ν : Type}

theorem eval_rename_inl_witt_coefficient_bounds (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mv_eval_with_integer_and_ring_vars c x (rename (Sum.map id Sum.inl) F) = mv_eval_with_integer_and_ring_vars c (fun i => x (.inl i)) F := by
  simp only [mv_eval_with_integer_and_ring_vars, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem poly_eval_rename_inl (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_mod_p c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = eval_mod_p c (fun i => x (.inl i)) Θ a := by
  simp only [eval_mod_p, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => eval_rename_inl_witt_coefficient_bounds c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem witt_vector_coeff_zero_eval_witt_coefficient_bounds (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (mv_eval_with_integer_and_ring_vars c x F).coeff 0 = mv_eval_with_integer_and_ring_vars c (fun v => (x v).coeff 0) F :=
  eval_commutes_ring_hom WittVector.constantCoeff c x F

theorem witt_vector_coeff_zero_poly_eval (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (eval_mod_p c x Θ a).coeff 0 = eval_mod_p c (fun v => (x v).coeff 0) (Θ.coeff 0) a :=
  poly_eval_commutes_ring_hom WittVector.constantCoeff c x Θ a

theorem truncate_coeff_eq_witt_coefficient_bounds {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_vector_truncation_agreement_witt_coefficient_bounds {n : ℕ} {a b : WittVector p S} (h : witt_vector_truncation_agreement_core_diophantine_approximation n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem truncated_witt_mul_coeff_zero {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem truncate_succ_coeff_zero {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem truncate_unit_of_unit_coeff0 {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact valuation_weight_filtration.unit_witt_vector_frobenius_truncation h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem ev_congr_coeff {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : tree_truncation_data p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : computable_with_exp_bound K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end lifted_filtration_polynomial_filtration

section of_level_set_bound
variable {Φ : Type} {s m : ℕ}

def index_embedding_witt_coefficient_bounds : Φ ⊕ index_type_witt_coefficient_bounds s m → tree_node_tree_pullback_submodule fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def ghost_component_index_witt_coefficient_bounds : tree_node_tree_pullback_submodule fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem index_embedding_inl (a : Φ) : (index_embedding_witt_coefficient_bounds (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem index_embedding_inr_inl (v : Option (Fin s) × Fin (m + 1)) :
    (index_embedding_witt_coefficient_bounds (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem index_embedding_inr_inr (i : Fin s) :
    (index_embedding_witt_coefficient_bounds (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def homogenize_poly_witt_coefficient_bounds (D : ℕ) (R : MvPolynomial (Φ ⊕ index_type_witt_coefficient_bounds s m) K) :
    computable_with_exp_bound K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single ghost_component_index_witt_coefficient_bounds (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b) +
    Finsupp.mapDomain index_embedding_witt_coefficient_bounds b) (R.coeff b)

theorem prod_weight_factorization {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : index_type_witt_coefficient_bounds s m → A)
    (b : Φ ⊕ index_type_witt_coefficient_bounds s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem aeval_homogenize_witt_coefficient_bounds {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ index_type_witt_coefficient_bounds s m) K)
    (hR : valuation_weight_filtration.mv_polynomial_weight_bounded (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) D R)
    (g : tree_node_tree_pullback_submodule (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : index_type_witt_coefficient_bounds s m → A)
    (hg : ∀ i, g (index_embedding_witt_coefficient_bounds i) = Sum.elim (fun a => g ghost_component_index_witt_coefficient_bounds * v a) L i) :
    aeval g (homogenize_poly_witt_coefficient_bounds D R) = g ghost_component_index_witt_coefficient_bounds ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [homogenize_poly_witt_coefficient_bounds, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g ghost_component_index_witt_coefficient_bounds ^ D = g ghost_component_index_witt_coefficient_bounds ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b) *
      g ghost_component_index_witt_coefficient_bounds ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [prod_weight_factorization, hD]
  ring

theorem witt_poly_degree_value (p : ℕ) [Fact p.Prime] {ι : Type} (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    monomial_weight p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem weighted_bound_inequality_witt_coefficient_bounds (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (imaginary_part_inequality : a ≤ 1)
    (elim_mem_z_a : ∀ y, ω (.inl y) = a) (h_inr_range : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ index_type_witt_coefficient_bounds s m) :
    ω (index_embedding_witt_coefficient_bounds i).1.1 * monomial_weight p (index_embedding_witt_coefficient_bounds i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) i : ℝ) + (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p) i : ℕ)) / (p : ℝ) ^ m := by
  have pm_intertwining : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [witt_poly_degree_value]
  rcases i with a' | v | i
  · rw [index_embedding_inl]
    simp [elim_mem_z_a, div_eq_mul_inv]
  · rw [index_embedding_inr_inl]
    simp only [Sum.elim_inr, Sum.elim_inl, index_to_nat_witt_coefficient_bounds, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (h_inr_range _).2) pm_intertwining.le
  · rw [index_embedding_inr_inr]
    simp only [Sum.elim_inr, elim_mem_z_a, index_to_nat_witt_coefficient_bounds, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right imaginary_part_inequality pm_intertwining.le

theorem mv_poly_degree_bound_membership (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ index_type_witt_coefficient_bounds s m) K)
    (hD : valuation_weight_filtration.mv_polynomial_weight_bounded (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) D R) (hκ : valuation_weight_filtration.mv_polynomial_weight_bounded (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (imaginary_part_inequality : a ≤ 1) (elim_mem_z_a : ∀ y, ω (.inl y) = a)
    (h_inr_range : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    homogenize_poly_witt_coefficient_bounds D R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have pm_intertwining : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine mem_closed_sublevel_iff.2 fun e he => ?_
  rw [homogenize_poly_witt_coefficient_bounds, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have coroot_commutes_with_other_e := mem_support_iff.2 kernel_nonzero
  rw [Finset.mem_singleton.1 (support_monomial_subset coroot_commutes_with_other_e), weighted_sum_additive_in_finsupp]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b
  set inductive_step_propagation := Finsupp.weight (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p) : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b
  have h_nonzero_points_sum : dual_vector_sum_formula p ω (Finsupp.single (ghost_component_index_witt_coefficient_bounds (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [dual_vector_sum_formula, Finsupp.weight_single, witt_poly_degree_value]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [elim_mem_z_a, nsmul_eq_mul, pow_zero]
    ring
  have is_unit_preserved_under_ring_map : dual_vector_sum_formula p ω (Finsupp.mapDomain index_embedding_witt_coefficient_bounds b) ≤ (a * W₁ + inductive_step_propagation) / (p : ℝ) ^ m := by
    simp only [dual_vector_sum_formula, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * monomial_weight p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + inductive_step_propagation) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) i : ℝ) + (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, inductive_step_propagation, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (weighted_bound_inequality_witt_coefficient_bounds p ω a imaginary_part_inequality elim_mem_z_a h_inr_range i) (Nat.cast_nonneg _)
  rw [h_nonzero_points_sum]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (inductive_step_propagation : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + dual_vector_sum_formula p ω (Finsupp.mapDomain index_embedding_witt_coefficient_bounds b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + inductive_step_propagation) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + inductive_step_propagation) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) pm_intertwining.le

end of_level_set_bound

section algebra
variable {R : Type} [CommRing R]

theorem eval_mod_p_at_zero_is_zero {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : eval_mod_p c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem unit_cancellation_witt_coefficient_bounds {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem unit_cancellation_with_factorization {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem unit_power_cancellation_witt_coefficient_bounds {D dl U t y Z z index_type_b_index_type_construction quasi_regular_sequence h_witt_coefficient_2 ring_element : R} {a b poly_range_in_domain en ε : ℕ} (hab : b + en = a + poly_range_in_domain + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * h_witt_coefficient_2)
    (hz : D * Z = z) (reduction_coordinate_height_dichotomy : dl * U ^ poly_range_in_domain * z = D * U ^ en * ring_element) (coeff_zero_ne : dl * index_type_b_index_type_construction = h_witt_coefficient_2) (hGf : dl * quasi_regular_sequence = ring_element)
    (hinv : quasi_regular_sequence * index_type_b_index_type_construction = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * index_type_b_index_type_construction :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * coeff_zero_ne)
  have e2 : U ^ poly_range_in_domain * Z = U ^ en * quasi_regular_sequence :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ poly_range_in_domain * hz + reduction_coordinate_height_dichotomy - D * U ^ en * hGf)
  refine (hU.pow (a + poly_range_in_domain)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ poly_range_in_domain * Z) * e1 + U ^ b * index_type_b_index_type_construction * e2 + U ^ b * U ^ en * hinv

theorem unit_power_substitution {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem unit_cross_identity {D dl U Z z Ξ unit_cross_val : R} {poly_range_in_domain en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (reduction_coordinate_height_dichotomy : dl * U ^ poly_range_in_domain * z = D * U ^ en * Ξ) (hχ : dl * unit_cross_val = Ξ) : unit_cross_val * U ^ en = U ^ poly_range_in_domain * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ poly_range_in_domain) * hz - reduction_coordinate_height_dichotomy + D * U ^ en * hχ)

theorem unit_power_factorization {U restricted_subring_mem β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (log_bound : U ^ (N * q) * restricted_subring_mem = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : restricted_subring_mem = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [log_bound, pow_mul G, ← hβ]
  ring

end algebra

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
