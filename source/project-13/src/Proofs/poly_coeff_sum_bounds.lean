import Proofs.monomial_evaluation_computations
import Proofs.good_model_mobius_branch

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.graded_valuation_witt_vectors
  bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

private def polynomial_coefficient_norm (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, mv_polynomial_coefficient_sum_abs (q.coeff k)

private theorem poly_coeff_sum_support_subset {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : polynomial_coefficient_norm q = ∑ k ∈ t, mv_polynomial_coefficient_sum_abs (q.coeff k) := by
  unfold polynomial_coefficient_norm
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, nat_abs_sum_zero]

private theorem poly_coeff_sum_coeff_leq (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    mv_polynomial_coefficient_sum_abs (q.coeff k) ≤ polynomial_coefficient_norm q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => mv_polynomial_coefficient_sum_abs (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, nat_abs_sum_zero]
    exact Nat.zero_le _

private theorem coeff_norm_triangle_inequality (p q : Polynomial (MvPolynomial σ ℤ)) :
    polynomial_coefficient_norm (p + q) ≤ polynomial_coefficient_norm p + polynomial_coefficient_norm q := by
  classical
  rw [poly_coeff_sum_support_subset (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    poly_coeff_sum_support_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    poly_coeff_sum_support_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact subadditivity_of_complexity _ _

private theorem coeff_norm_finset_sum_le {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polynomial_coefficient_norm (∑ i ∈ t, f i) ≤ ∑ i ∈ t, polynomial_coefficient_norm (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polynomial_coefficient_norm]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_triangle_inequality _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial (n : ℕ) (P : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (Polynomial.monomial n P) ≤ mv_polynomial_coefficient_sum_abs P := by
  classical
  rw [poly_coeff_sum_support_subset (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem weight_mul_le_product (p q : Polynomial (MvPolynomial σ ℤ)) :
    polynomial_coefficient_norm (p * q) ≤ polynomial_coefficient_norm p * polynomial_coefficient_norm q := by
  calc polynomial_coefficient_norm (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mv_polynomial_coefficient_sum_abs (p.coeff i) * mv_polynomial_coefficient_sum_abs (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (coeff_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (coeff_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (coeff_norm_monomial _ _).trans (content_submultiplicative _ _)
    _ = polynomial_coefficient_norm p * polynomial_coefficient_norm q := by unfold polynomial_coefficient_norm; rw [Finset.sum_mul_sum]

private def field_structure_field_extension_transfer (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ polynomial_coefficient_norm q ≤ 2 ^ w

private theorem field_structure_field_extension_transfer.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : field_structure_field_extension_transfer d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : field_structure_field_extension_transfer d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem field_structure_field_extension_transfer.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : field_structure_field_extension_transfer d t
    w p)
    (h' : field_structure_field_extension_transfer d' t' w' q) : field_structure_field_extension_transfer (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (weight_mul_le_product p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem bound_const_number_field_approximation_and_witt_vectors {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : mv_polynomial_coefficient_sum_abs P ≤
    2 ^ w) :
    field_structure_field_extension_transfer 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (coeff_norm_monomial 0 P).trans hw

private theorem field_structure_field_extension_transfer.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : field_structure_field_extension_transfer d t w q) (n :
    ℕ) :
    field_structure_field_extension_transfer (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using bound_const_number_field_approximation_and_witt_vectors (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [max_coeff_one_polynomial_l1_norm_height]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem bound_from_degree {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g
    q) :
    field_structure_field_extension_transfer g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc polynomial_coefficient_norm q = ∑ k ∈ Finset.range (g + 1), mv_polynomial_coefficient_sum_abs (q.coeff k) :=
        poly_coeff_sum_support_subset fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem field_structure_field_extension_transfer.bound_implies_degree {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : field_structure_field_extension_transfer d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : bounded_univariate_poly_of_mv B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((poly_coeff_sum_coeff_leq q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem weight_rename_le {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    mv_polynomial_coefficient_sum_abs (rename f P) ≤ mv_polynomial_coefficient_sum_abs P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, mv_polynomial_l1_norm_monomial]

private theorem field_structure_field_extension_transfer.bound_map_rename {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : field_structure_field_extension_transfer d t w q) : field_structure_field_extension_transfer d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [poly_coeff_sum_support_subset (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact weight_rename_le _ _

private theorem weight_X_eq_one_number_field_approximation_and_witt_vectors (i : σ) : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, mv_polynomial_l1_norm_monomial]
  rfl

end approximation_condition_weighted_triple_approximation

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def sum_inr_inl_embedding (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def extend_polynomial (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (sum_inr_inl_embedding η)).toRingHom

private def monomial_product_eta (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def witness_polynomial_number_field_approximation_and_witt_vectors (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (sum_inr_inl_embedding η) dl ^ (g + 2) * monomial_product_eta (fun _ => g * g + g + 1)

private def index_zero_index_type_constructors_3 (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  extend_polynomial η (𝓜.el φ₁) ^ a₁ * extend_polynomial η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (sum_inr_inl_embedding η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      monomial_product_eta fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def construct_system (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) (𝒞 : computation_structure Φ η ψ ζ) (b D g : ℕ) :
    auxiliary_decomposition_data_height_bound_specialization γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g
  W := extend_polynomial η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => index_zero_index_type_constructors_3 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (index_zero_index_type_constructors_3 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => index_zero_index_type_constructors_3 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := index_zero_index_type_constructors_3 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem evaluation_rename_commutes_number_field_approximation_and_witt_vectors (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_split_vars_hom c x (rename (sum_inr_inl_embedding η) P) = eval_split_vars_hom c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ sum_inr_inl_embedding η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [eval_split_vars_hom, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem eval_eta_rename_inl (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom c x Θ (extend_polynomial η q) = poly_eval_via_split_hom c (fun l => x (.inl l)) Θ q := by
  unfold poly_eval_via_split_hom extend_polynomial
  rw [Polynomial.eval₂_map, show (eval_split_vars_hom c x).comp (rename (sum_inr_inl_embedding η)).toRingHom =
    eval_split_vars_hom c (fun l => x (.inl l)) from RingHom.ext fun P => evaluation_rename_commutes_number_field_approximation_and_witt_vectors c x P]

private theorem eval_monomial_eta_product (k : η → ℕ) : eval_split_vars_hom c x (monomial_product_eta k) = ∏ j, x (.inr j) ^ k j := by
  simp only [monomial_product_eta, map_prod, map_pow, eval_split_vars_hom, eval₂Hom_X', Sum.elim_inr]

private theorem eval_eta_power_formula (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    eval_split_vars_hom c x (witness_polynomial_number_field_approximation_and_witt_vectors η dl g) =
      eval_split_vars_hom c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [witness_polynomial_number_field_approximation_and_witt_vectors, map_mul, map_pow, evaluation_rename_commutes_number_field_approximation_and_witt_vectors, eval_monomial_eta_product]

omit [Fintype η] in
private theorem eval_mul_homomorphism (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    poly_eval_via_split_hom c x Θ (p * q) = poly_eval_via_split_hom c x Θ p * poly_eval_via_split_hom c x Θ q := Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem eval_pow_homomorphism (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    poly_eval_via_split_hom c x Θ (p ^ n) = poly_eval_via_split_hom c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem eval_rename_constant (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    poly_eval_via_split_hom c x Θ (Polynomial.C P) = eval_split_vars_hom c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem unit_times_inr_power {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem eval_formula_number_field_approximation_and_witt_vectors (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) (g : ℕ)
    (boolean_component_weight : ∀ f, eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl * v f = poly_eval_via_split_hom c (fun l => x (.inl l)) Θ (𝓜.el
                              f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    poly_eval_via_split_hom c x Θ (index_zero_index_type_constructors_3 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      eval_split_vars_hom c x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) : S)) := by
  have H_product_rule : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (unit_times_inr_power x u hx k hk j).symm
  have hK : eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl ^ a₁ * eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [index_zero_index_type_constructors_3, eval_mul_homomorphism, eval_mul_homomorphism, eval_pow_homomorphism, eval_pow_homomorphism, eval_rename_constant, eval_eta_rename_inl,
    eval_eta_rename_inl, map_mul, map_pow, evaluation_rename_commutes_number_field_approximation_and_witt_vectors, eval_monomial_eta_product, eval_eta_power_formula, ←
        boolean_component_weight, ← boolean_component_weight,
    H_product_rule, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem eval_beta_component_number_field_approximation_and_witt_vectors (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) (𝒞 : computation_structure Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.size_parameter_class g)
    (h_derivative_2 : b + D ≤ g)
    (boolean_component_weight : ∀ f, eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl * v f = poly_eval_via_split_hom c (fun l => x (.inl l)) Θ (𝓜.el
                              f))
    (f : ψ × Φ) :
    poly_eval_via_split_hom c x Θ ((construct_system 𝓜 𝒞 b D g).β f) =
      eval_split_vars_hom c x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) * 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have house_pow_le_pow_house : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change poly_eval_via_split_hom c x Θ (index_zero_index_type_constructors_3 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [eval_formula_number_field_approximation_and_witt_vectors c x u hx Θ v 𝓜 g boolean_component_weight _ _ _ _ _ (by omega) hk]
  unfold computation_structure.eval_powered_monomial_monomial_evaluation_computations computation_structure.power_param monomial_evaluation_witt_vector_approximation_2
  rw [mul_pow, ← Units.val_pow_eq_pow_val, house_pow_le_pow_house]
  ring

private theorem eval_z_component (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) (𝒞 : computation_structure Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.size_parameter_class g)
    (boolean_component_weight : ∀ f, eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl * v f = poly_eval_via_split_hom c (fun l => x (.inl l)) Θ (𝓜.el
                              f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    poly_eval_via_split_hom c x Θ ((construct_system 𝓜 𝒞 b D g).z f i) =
      eval_split_vars_hom c x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) * 𝒞.extended_monomial_eval 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change poly_eval_via_split_hom c x Θ ((𝒞.z f.1 i).elim 0 fun μ => index_zero_index_type_constructors_3 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.indicator_map v u
      f.1 i
    unfold computation_structure.indicator_map
    cases hz : 𝒞.z f.1 i with
    | none => simp [poly_eval_via_split_hom]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [eval_formula_number_field_approximation_and_witt_vectors c x u hx Θ v 𝓜 g boolean_component_weight _ _ _ _ _ (by omega) hk, monomial_evaluation_witt_vector_approximation_2]
      ring
  · cases o with
    | none =>
      change poly_eval_via_split_hom c x Θ (index_zero_index_type_constructors_3 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv f.2))
      rw [eval_formula_number_field_approximation_and_witt_vectors c x u hx Θ v 𝓜 g boolean_component_weight _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change poly_eval_via_split_hom c x Θ (index_zero_index_type_constructors_3 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [eval_formula_number_field_approximation_and_witt_vectors c x u hx Θ v 𝓜 g boolean_component_weight _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem monomial_total_degree_bound_number_field_approximation_and_witt_vectors (k : η → ℕ) :
    (monomial_product_eta (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem monomial_some_degree_le_one (k : η → ℕ) : mv_polynomial_coefficient_sum_abs (monomial_product_eta (γ := γ) (s := s) k) ≤ 1 :=
  (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ((Finset.prod_le_prod fun j _ =>
    (nat_abs_sum_pow_le_algebraic_height_bounds_5 _ _).trans (by rw [weight_X_eq_one_number_field_approximation_and_witt_vectors, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem rename_monomial_degree_bound (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) {g : ℕ} (h_size_bound_5 : bounded_model_condition g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (sum_inr_inl_embedding η) 𝓜.dl ^ r * monomial_product_eta k).totalDegree ≤ r * g + ∑ j, k j ∧
      mv_polynomial_coefficient_sum_abs (rename (sum_inr_inl_embedding η) 𝓜.dl ^ r * monomial_product_eta k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans h_size_bound_5.2.1.1))) (monomial_total_degree_bound_number_field_approximation_and_witt_vectors
        k)), ?_⟩
  calc _ ≤ mv_polynomial_coefficient_sum_abs (rename (sum_inr_inl_embedding η) 𝓜.dl ^ r) * mv_polynomial_coefficient_sum_abs (monomial_product_eta (γ := γ) (s := s) k) :=
      content_submultiplicative _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((nat_abs_sum_pow_le_algebraic_height_bounds_5 _ _).trans
        (Nat.pow_le_pow_left ((weight_rename_le _ _).trans h_size_bound_5.2.1.2) r)) (monomial_some_degree_le_one k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem bound_number_field_approximation_and_witt_vectors_2 (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) {g : ℕ} (h_size_bound_5 : bounded_model_condition g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    field_structure_field_extension_transfer (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (index_zero_index_type_constructors_3 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have slope_eq_lambda : ∀ f, field_structure_field_extension_transfer g g (2 * g) (extend_polynomial η (𝓜.el f)) := fun f =>
    (bound_from_degree (h_size_bound_5.2.2.2.1 f)).bound_map_rename _
  have hC := rename_monomial_degree_bound 𝓜 h_size_bound_5 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((slope_eq_lambda φ₁).pow a₁).mul ((slope_eq_lambda φ₂).pow a₂)).mul (bound_const_number_field_approximation_and_witt_vectors hC.1 hC.2)

private theorem bound_number_field_approximation_and_witt_vectors_3 (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) {g : ℕ} (h_size_bound_5 : bounded_model_condition g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    bounded_univariate_poly_of_mv (8 * (g + 2) ^ 3) (index_zero_index_type_constructors_3 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (bound_number_field_approximation_and_witt_vectors_2 𝓜 h_size_bound_5 φ₁ a₁ φ₂ a₂ k).bound_implies_degree ?_ ?_ ?_ <;> omega

private theorem bound_number_field_approximation_and_witt_vectors_4 (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) {g : ℕ} (h_size_bound_5 : bounded_model_condition g 𝓜)
    (hη : Fintype.card η ≤ g) : main_estimates_and_descent (8 * (g + 2) ^ 3) (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) := by
  have h := rename_monomial_degree_bound (η := η) 𝓜 h_size_bound_5 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem poly_height_le_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    bounded_univariate_poly_of_mv a q)
    (hab : a ≤ b) : bounded_univariate_poly_of_mv b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem growth_function_lower_bound_number_field_approximation_and_witt_vectors_5 {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, tower_growth_result⟩ := h
  have homogeneous_component_id : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold tower_growth_function_number_field_approximation_and_witt_vectors; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (h_growth_axioms y)
  have is_match_at : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (homogeneous_component_id _)
  have z_sub_x_ne_zero : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have reduction_coordinate_height_dichotomy : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ z_sub_x_ne_zero
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) reduction_coordinate_height_dichotomy
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := h_growth_axioms g
    _ ≤ G (G^[8] g) := hmono (is_match_at 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := tower_growth_result g

theorem witt_vector_rational_construction_vanishing : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_structure_existence := by
  intro a G G' reduce_polynomial_identity_to_S γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g h_size_bound_5 h𝒞 h_derivative_2
  have hN := growth_function_lower_bound_number_field_approximation_and_witt_vectors_5 reduce_polynomial_identity_to_S g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨construct_system 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := bound_number_field_approximation_and_witt_vectors_4 𝓜 h_size_bound_5 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((bound_from_degree h_size_bound_5.2.2.1).bound_map_rename _).bound_implies_degree (by omega) (by omega) hg
  · refine poly_height_le_mono ?_ hN
    rcases i with i | _ | φ
    · change bounded_univariate_poly_of_mv _ ((𝒞.z f.1 i).elim 0 fun μ => index_zero_index_type_constructors_3 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine bound_number_field_approximation_and_witt_vectors_3 𝓜 h_size_bound_5 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact bound_number_field_approximation_and_witt_vectors_3 𝓜 h_size_bound_5 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact bound_number_field_approximation_and_witt_vectors_3 𝓜 h_size_bound_5 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine poly_height_le_mono (bound_number_field_approximation_and_witt_vectors_3 𝓜 h_size_bound_5 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change eval_split_vars_hom c x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) = 0
      rw [eval_eta_power_formula, h0, zero_pow (by omega), zero_mul]
    have hW' : poly_eval_via_split_hom c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (eval_eta_rename_inl c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => poly_eval_via_split_hom c (fun l => x (.inl l)) Θ (𝓜.el f) /
      eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change poly_eval_via_split_hom c x Θ (Polynomial.derivative (extend_polynomial η 𝓜.W)) ≠ 0
    rw [extend_polynomial, Polynomial.derivative_map, ← extend_polynomial, eval_eta_rename_inl]
    exact h1.ne_zero
  · intro p _ n e c weighted_monomial_function
    obtain ⟨m, A, P, h, hh, total_coeff_degree, h_sigma, hsum⟩ := weighted_monomial_function
    choose R hR algebra_map_injective using fun i => (h_sigma i).2
    refine ⟨m, A, R, h, hh, total_coeff_degree, fun i => ⟨(h_sigma i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW morphism_evaluation_at_points hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have h_dual_deriv : IsUnit (eval_split_vars_hom c' x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g)) := WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have h_is_unit_4 := h_dual_deriv
    rw [eval_eta_power_formula] at h_is_unit_4
    have hdl : IsUnit (eval_split_vars_hom c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) h_is_unit_4
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) h_is_unit_4
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : tree_lift_data p Φ S := fun f => ↑hdl.unit⁻¹ * poly_eval_via_split_hom c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have boolean_component_weight : ∀ f, eval_split_vars_hom c' (fun l => x (.inl l)) 𝓜.dl * v f =
        poly_eval_via_split_hom c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have existence_special_eigenvector : witt_vector_map_condition 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (eval_eta_rename_inl c' x Θ 𝓜.W).symm.trans hW, boolean_component_weight⟩
    refine ⟨fun i => ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (P i), fun i f => ?_, hsum S _ Θ v existence_special_eigenvector⟩
    change ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (P i) = _
    rw [algebra_map_injective i f S _ Θ v u existence_special_eigenvector]
    have h_beta_first : β f = 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f :=
      h_dual_deriv.mul_left_cancel ((hβ f).trans (eval_beta_component_number_field_approximation_and_witt_vectors c' x u hx Θ v 𝓜 𝒞 h𝒞 h_derivative_2 boolean_component_weight f))
    have h_char_eval : ∀ i, Z f i = 𝒞.extended_monomial_eval 𝓜.inv v u f i := fun i => by
      have h1 : eval_split_vars_hom c' x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) * Z f i = poly_eval_via_split_hom c' x Θ ((construct_system 𝓜 𝒞 b D
          g).z f i) :=
        morphism_evaluation_at_points f i
      rw [eval_z_component c' x u hx Θ v 𝓜 𝒞 h𝒞 boolean_component_weight f i] at h1
      exact h_dual_deriv.mul_left_cancel h1
    have z_eq_eval_sum : Z f = 𝒞.extended_monomial_eval 𝓜.inv v u f := funext h_char_eval
    rw [h_beta_first, z_eq_eval_sum]
  · intro F _ c t ϑ v u hP x
    have hdl : eval_split_vars_hom c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have boolean_component_weight : ∀ f, eval_split_vars_hom c (fun l => x (.inl l)) 𝓜.dl * v f =
        poly_eval_via_split_hom c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : eval_split_vars_hom c x (witness_polynomial_number_field_approximation_and_witt_vectors η 𝓜.dl g) ≠ 0 := by
      rw [eval_eta_power_formula]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (eval_eta_rename_inl c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [eval_z_component c x u hx ϑ v 𝓜 𝒞 h𝒞 boolean_component_weight f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [eval_beta_component_number_field_approximation_and_witt_vectors c x u hx ϑ v 𝓜 𝒞 h𝒞 h_derivative_2 boolean_component_weight f]
      exact mul_div_cancel_left₀ _ hD0

end bounded_height_framework.V.four_distinct_indices
