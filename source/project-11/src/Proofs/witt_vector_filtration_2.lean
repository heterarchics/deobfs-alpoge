import Proofs.witt_vector_eval
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def witt_vector_of_variable {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (computable_with_exp_bound K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem witt_vector_map_expansion_polynomial_system_degree_bounds {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (computable_with_exp_bound K fun _ : ι => m + 1) →+* S) (e : computable_with_exp_bound K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (teichm_ller_lift p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [witt_vector_linear_combination_polynomial_system_degree_bounds_2, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [witt_vector_of_variable, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem ev_coeff_in_submodule [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : computable_with_exp_bound K fun _ : Fin N
    => m + 1)
    (topologically_generates : Submodule K (computable_with_exp_bound K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (evaluated_witt_vector_sum p K m N y a)
        Q ∈ topologically_generates)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m))
        Q).coeff α ∈ topologically_generates := by
  set G := ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (evaluated_witt_vector_sum p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := ev_map_commute (K := K)
      ((aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) fun v => (C (x v) : computable_with_exp_bound K fun _ : ι => m +
          1)).restrictScalars K)
      (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have existence_special_eigenvector : witt_vector_family.map (((aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) fun v => (C (x v) : computable_with_exp_bound K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (computable_with_exp_bound K fun _ : ι => m + 1) →ₐ[K] computable_with_exp_bound K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (computable_with_exp_bound K fun _ : ι => m + 1) →+* computable_with_exp_bound K fun _ : ι => m + 1)
        (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m)) =
          evaluated_witt_vector_sum p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [witt_vector_family.map, witt_vector_map_expansion_polynomial_system_degree_bounds p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [evaluated_witt_vector_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, existence_special_eigenvector]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff topologically_generates (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x, eval x H = φ (aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have H_product_rule : (∏ i ∈ d.support, (C (x i) : computable_with_exp_bound K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, H_product_rule, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have h_alg_indep_apply : H = 0 := MvPolynomial.funext fun x => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, h_alg_indep_apply]
  simp

theorem weight_bound_from_gamma {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : computable_with_exp_bound K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (computable_with_exp_bound K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m) i) := by
    intro i
    unfold witt_vector_linear_combination_polynomial_system_degree_bounds_2
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ => (valuation_weight_filtration.coeff_in_filter_scaled.mul (δ := 0) ?_ ?_).approx_eq_gamma (add_zero 1)
    · intro j _
      simp only [witt_vector_of_variable, WittVector.coeff_mk]
      convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := computable_with_exp_bound K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := filtration_bound_from_coefficients (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (computable_with_exp_bound K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (valuation_weight_filtration.weight_filtration_monotone _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (mem_closed_sublevel_iff.1 hQ) a ha
      rw [weight_one_eval_formula] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (level_weight p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((level_weight p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (valuation_weight_filtration.weight_filtration_mem_iff.1 hmem) α hα
  rw [valuation_weight_filtration.weight_as_integer_sum] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section norm_axiomatization_property
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def filtration_on_mv_polynomial (σ : Type) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem filtration_monotone_height_and_lattice_definitions_2 (σ : Type) : Monotone (filtration_on_mv_polynomial p K ι m σ).F :=
  fun _ _ hxy _ hP β => valuation_weight_filtration.weight_filtration_monotone (R := K) _ hxy (hP β)

theorem product_in_filtered_ideal {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (filtration_on_mv_polynomial p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (filtration_on_mv_polynomial p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1)) r ∈ (filtration_on_mv_polynomial p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _
    · exact zero_mem _
  have h := valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight (R := K) (filtration_on_mv_polynomial p K ι m σ) (filtration_monotone_height_and_lattice_definitions_2 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem membership_from_integer_bound {P : computable_with_exp_bound K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ := by
  refine mem_closed_sublevel_iff.2 fun μ hμ => ?_
  have h1 := (valuation_weight_filtration.weight_filtration_mem_iff.1 hP) μ hμ
  rw [valuation_weight_filtration.weight_as_integer_sum] at h1
  have h2 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : field_extension_degree p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end norm_axiomatization_property

theorem evaluation_submodule_membership_result : evaluation_submodule_membership := by
  intro p _ K _ _ ι _ _ N m y Q γ topologically_generates hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (computable_with_exp_bound K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have pred_trace : ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (ev_witt_truncation_invariant fun i => ?_) Q
    simp only [witt_vector_linear_combination_polynomial_system_degree_bounds_2, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m))
            Q) := by
    have h := ev_map_commute (K := K) ((aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) f).restrictScalars K)
      (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have existence_special_eigenvector : witt_vector_family.map (((aeval (R := computable_with_exp_bound K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (computable_with_exp_bound K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (computable_with_exp_bound K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (computable_with_exp_bound K fun _ : ι => m + 1) →+* MvPolynomial σ (computable_with_exp_bound K fun _ :
              ι => m + 1))
        (witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K (Fin (N - 1) × ℕ) m N y (witt_vector_of_variable p K m)) =
          witt_vector_linear_combination_polynomial_system_degree_bounds_2 p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [witt_vector_family.map, witt_vector_map_expansion_polynomial_system_degree_bounds p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, existence_special_eigenvector]
  have in_tsch_eval : ∀ v, f v ∈ (filtration_on_mv_polynomial p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with boolean_component_weight
    · exact ha v.1 v.2 boolean_component_weight β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [pred_trace, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (ev_coeff_in_submodule p K m y Q topologically_generates hNN α) ?_
  refine membership_from_integer_bound p K ι m (product_in_filtered_ideal p K ι m σ c f in_tsch_eval α β) ?_
  have hw := weight_bound_from_gamma p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
