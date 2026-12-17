import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def aeval_height_bound_height_valuation_bounds (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem homogeneous_eval_nonzero_second (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    aeval_height_bound_height_valuation_bounds n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [aeval_height_bound_height_valuation_bounds, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem homogeneous_eval_zero_second (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    aeval_height_bound_height_valuation_bounds n A v = A.coeff n * v 0 ^ n := by
  rw [aeval_height_bound_height_valuation_bounds, Finset.sum_eq_single n]
  · simp
  · intro t ht alternative_bound_from_bundle_holds
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem homogeneous_eval_mul (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : aeval_height_bound_height_valuation_bounds (n + m) (A * B) v = aeval_height_bound_height_valuation_bounds n A v * aeval_height_bound_height_valuation_bounds m B v := by
  by_cases h1 : v 1 = 0
  · rw [homogeneous_eval_zero_second _ _ _ h1, homogeneous_eval_zero_second _ _ _ h1, homogeneous_eval_zero_second _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [homogeneous_eval_nonzero_second _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, homogeneous_eval_nonzero_second _ _ hA _ h1,
      homogeneous_eval_nonzero_second _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem homogeneous_eval_add (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : aeval_height_bound_height_valuation_bounds n (A + B) v = aeval_height_bound_height_valuation_bounds n A v + aeval_height_bound_height_valuation_bounds n B v := by
  simp [aeval_height_bound_height_valuation_bounds, add_mul, Finset.sum_add_distrib]

theorem homogeneous_eval_smul_diophantine_approximation_main_2 (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : aeval_height_bound_height_valuation_bounds n (C a * A) v = a * aeval_height_bound_height_valuation_bounds n A v := by
  simp [aeval_height_bound_height_valuation_bounds, Finset.mul_sum, mul_assoc]

theorem homogeneous_eval_X_pow (n : ℕ) (v : Fin 2 → K) : aeval_height_bound_height_valuation_bounds n (X ^ n) v = v 0 ^ n := by
  rw [aeval_height_bound_height_valuation_bounds, Finset.sum_eq_single n]
  · simp
  · intro t _ alternative_bound_from_bundle_holds; simp [coeff_X_pow, alternative_bound_from_bundle_holds]
  · intro h; simp at h

theorem homogeneous_eval_one (n : ℕ) (v : Fin 2 → K) : aeval_height_bound_height_valuation_bounds n (1 : K[X]) v = v 1 ^ n := by
  rw [aeval_height_bound_height_valuation_bounds, Finset.sum_eq_single 0]
  · simp
  · intro t _ height_of_finite_family_nonneg; simp [coeff_one, height_of_finite_family_nonneg]
  · intro h; simp at h

def binomial_form (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem binomial_form_nonzero (n : ℕ) {v : Fin 2 → K} (fatou_component : v ≠ 0) : binomial_form n v ≠ 0 := by
  intro h
  apply fatou_component
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev coefficient_index_diophantine_approximation_main_2 (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev row_index (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def special_degree (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : row_index n) : coefficient_index_diophantine_approximation_main_2 n → K
  | none => if (i.2 : ℕ) = special_degree n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def approx_ring_hom_properties (n : ℕ) (c : coefficient_index_diophantine_approximation_main_2 n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem poly_from_coeffs_coeff_diophantine_approximation_main_2_3 (n : ℕ) (c : coefficient_index_diophantine_approximation_main_2 n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (approx_ring_hom_properties n c k j).coeff t = c (some (k, j, t)) := by
  simp [approx_ring_hom_properties, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem poly_from_coeffs_natDegree_bound_diophantine_approximation_main_2 (n : ℕ) (c : coefficient_index_diophantine_approximation_main_2 n → K) (k j : Fin 2) : (approx_ring_hom_properties n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem row_dot_product_decomposition (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : coefficient_index_diophantine_approximation_main_2 n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, approx_ring_hom_properties n c k j * P j).coeff e + (if (e : ℕ) = special_degree n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, approx_ring_hom_properties, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem vanishing_rows_implies_polynomial_identity (n : ℕ) (P : Fin 2 → K[X]) (total_coeff_degree : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : coefficient_index_diophantine_approximation_main_2 n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, approx_ring_hom_properties n c k j * P j + C (c₀ * c none) * X ^ special_degree n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [row_dot_product_decomposition] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, approx_ring_hom_properties n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (poly_from_coeffs_natDegree_bound_diophantine_approximation_main_2 n c k j) (total_coeff_degree j))
    have h1 : (∑ j, approx_ring_hom_properties n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ special_degree n k := by unfold special_degree; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem constant_term_nonzero (n : ℕ) (P : Fin 2 → K[X]) (total_coeff_degree : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : coefficient_index_diophantine_approximation_main_2 n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, approx_ring_hom_properties n c k j = 0 := by
    intro k
    have e := vanishing_rows_implies_polynomial_identity n P total_coeff_degree c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (approx_ring_hom_properties n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (poly_from_coeffs_natDegree_bound_diophantine_approximation_main_2 n c k j)
    rcases htop with h | h
    · have h_divides : (P 0).natDegree = n + 1 := le_antisymm (total_coeff_degree 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : approx_ring_hom_properties n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_divides]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(approx_ring_hom_properties n c k 0), by linear_combination e⟩
      have k_nonneg : approx_ring_hom_properties n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨k_nonneg, h1⟩
    · have h_divides : (P 1).natDegree = n + 1 := le_antisymm (total_coeff_degree 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have k_nonneg : approx_ring_hom_properties n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_divides]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(approx_ring_hom_properties n c k 1), by linear_combination e⟩
      have h1 : approx_ring_hom_properties n c k 1 = 0 := by
        rw [k_nonneg, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨k_nonneg, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [poly_from_coeffs_coeff_diophantine_approximation_main_2_3] using this

theorem underdetermined_system_nontrivial_kernel {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem binomial_form_logHeight_bound (n : ℕ) {v : Fin 2 → K} (fatou_component : v ≠ 0) :
    logHeight (binomial_form n v) ≤ n * logHeight v := by
  have h_log_height_4 := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => fatou_component)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_log_height_4
  rw [← h_log_height_4]
  have : binomial_form n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, binomial_form]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem logHeight_domination {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem quadratic_integral_bound (h4 : compatible_valuation_family_structure.small_height_null_vector) (h0 : compatible_valuation_family_structure.galois_analytic_division_framework) (n : ℕ) (f : coprime_homogeneous_pair K (n + 1)) (v : Fin 2 → K)
    (fatou_component : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * log_height_of_coefficients (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.base_tag_true v) := by
  obtain ⟨hP, hQ, hcop, htop, h_deg, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set base_exp_two_b_pow_b := coefficient_matrix_height_comparison_framework (n + 1) ![f.F, f.G] with c_in_span
  set J := log_height_of_coefficients (n + 1) ![f.F, f.G] with left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![compatible_valuation_family_structure.regular_add_scalar f.F, compatible_valuation_family_structure.regular_add_scalar f.G] with h_closed_ball_prop
  have total_coeff_degree : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = base_exp_two_b_pow_b (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (h_deg k).1.symm, fun k => (h_deg k).2.symm⟩
  have form_eval_eq : ∀ j, aeval_height_bound_height_valuation_bounds (n + 1) (PP j) v = f.base_tag_true v j := by
    intro j
    rw [hact, aeval_height_bound_height_valuation_bounds, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, base_exp_two_b_pow_b p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := base_exp_two_b_pow_b p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine logHeight_domination base_exp_two_b_pow_b _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((total_coeff_degree j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (row_index n) < Fintype.card (coefficient_index_diophantine_approximation_main_2 n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := underdetermined_system_nontrivial_kernel (row n PP c₀) hcard
  obtain ⟨c', h_ratio_bound_6, hc', coefficient_result⟩ := h4 K (row_index n) (coefficient_index_diophantine_approximation_main_2 n) (row n PP c₀) J c j_squared_eq_neg_one hrows hc0 hc
  have hR : c' none ≠ 0 := constant_term_nonzero n PP total_coeff_degree hcop htop c₀ c' h_ratio_bound_6 hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have fiber_product_construction : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * binomial_form n v t) * f.base_tag_true v j := by
    intro k
    have hk := vanishing_rows_implies_polynomial_identity n PP total_coeff_degree c₀ c' hc' k
    have hk' : ∑ j, approx_ring_hom_properties n c' k j * PP j = C r * X ^ special_degree n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => aeval_height_bound_height_valuation_bounds (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, homogeneous_eval_add, homogeneous_eval_smul_diophantine_approximation_main_2] at h1
    rw [homogeneous_eval_mul n (n + 1) _ _ (poly_from_coeffs_natDegree_bound_diophantine_approximation_main_2 n c' k 0) (total_coeff_degree 0), homogeneous_eval_mul n (n + 1) _ _ (poly_from_coeffs_natDegree_bound_diophantine_approximation_main_2 n c' k 1) (total_coeff_degree 1),
      form_eval_eq, form_eval_eq] at h1
    have hX : aeval_height_bound_height_valuation_bounds (n + (n + 1)) (X ^ special_degree n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [special_degree, homogeneous_eval_X_pow], by simp [special_degree, homogeneous_eval_one]⟩
    have hA : ∀ j, aeval_height_bound_height_valuation_bounds n (approx_ring_hom_properties n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * binomial_form n v t := by
      intro j; rw [aeval_height_bound_height_valuation_bounds, Finset.sum_range]; simp only [poly_from_coeffs_coeff_diophantine_approximation_main_2_3, binomial_form]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → coefficient_index_diophantine_approximation_main_2 n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => binomial_form n v q.1 * f.base_tag_true v q.2
  have h_sum_elim_eq : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, fiber_product_construction k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have h_linear_map_3 := logHeight_linearMap_apply_le A z
  rw [h_sum_elim_eq, logHeight_pow, NumberField.totalWeight_eq_finrank] at h_linear_map_3
  have h_remaining_8 : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (binomial_form n v) + logHeight (f.base_tag_true v) :=
    logHeight_fun_mul_eq (binomial_form_nonzero n fatou_component) (hnz v fatou_component)
  have hm := binomial_form_logHeight_bound n fatou_component
  have h_card_eq_2 : (Fintype.card (coefficient_index_diophantine_approximation_main_2 n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have forall_approx_cond_d : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [h_card_eq_2] at coefficient_result
  rw [forall_approx_cond_d, hz] at h_linear_map_3
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem digit_value (h0 : compatible_valuation_family_structure.galois_analytic_division_framework) (n : ℕ) (f : coprime_homogeneous_pair K (n + 1)) (v : Fin 2 → K) (fatou_component : v ≠ 0) :
    logHeight (f.base_tag_true v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + log_height_of_coefficients (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.base_tag_true v = fun j => ∑ k, coefficient_matrix_height_comparison_framework (n + 1) ![f.F, f.G] (j, k) * binomial_form (n + 1) v k :=
    funext fun j => hact v j
  have h_linear_map_3 := logHeight_linearMap_apply_le (coefficient_matrix_height_comparison_framework (n + 1) ![f.F, f.G]) (binomial_form (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at h_linear_map_3
  have hm := binomial_form_logHeight_bound (n + 1) fatou_component
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at h_linear_map_3
  push_cast at hm
  unfold log_height_of_coefficients
  linarith

theorem lifting_from_hypotheses_diophantine_approximation_main_2 (h4 : compatible_valuation_family_structure.small_height_null_vector) (h0 : compatible_valuation_family_structure.galois_analytic_division_framework) : compatible_valuation_family_structure.log_height_iteration_bound := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v fatou_component
  have hL := quadratic_integral_bound h4 h0 n f v fatou_component
  have hU := digit_value h0 n f v fatou_component
  have j_squared_eq_neg_one : 0 ≤ log_height_of_coefficients (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_upper_bound_height_bounds_and_monotonicity : compatible_valuation_family_structure.S_bound f = finrank ℚ K + log_height_of_coefficients (n + 1) ![f.F, f.G] := rfl
  have l_ne_one : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have linear_le_tower : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by positivity
  rw [log_height_upper_bound_height_bounds_and_monotonicity, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg moller_character_formula quadratic_form_real_part_nonnegativity, mul_nonneg j_squared_eq_neg_one quadratic_form_real_part_nonnegativity, mul_nonneg moller_character_formula (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity),
      mul_nonneg j_squared_eq_neg_one (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity), mul_le_mul_of_nonneg_left l_ne_one moller_character_formula]
  · nlinarith [mul_nonneg moller_character_formula quadratic_form_real_part_nonnegativity, mul_nonneg j_squared_eq_neg_one quadratic_form_real_part_nonnegativity, mul_nonneg moller_character_formula (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity),
      mul_nonneg j_squared_eq_neg_one (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity), mul_le_mul_of_nonneg_left linear_le_tower moller_character_formula]

end Main
end height_comparison_framework.M
