import Proofs.filtered_witt_vector_poly

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

section Degree

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : number_field_height_closure.filtered_ring K R s H)

theorem power_in_scaled_space {x : R} {a : ℕ} (hx : x ∈ Φ.space a) (n : ℕ) : x ^ n ∈ Φ.space (a * n) := by
  induction n with
  | zero => simpa using Φ.one_mem
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul_mem ih hx

theorem prod_mem_space_of_mem_space {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ)
    (h : ∀ i ∈ t, y i ∈ Φ.space (e i)) : ∏ i ∈ t, y i ∈ Φ.space (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one_mem
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul_mem (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algebraMap_mem_space_zero (a : K) : algebraMap K R a ∈ Φ.space 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one_mem

theorem aeval_mem_space_totalDegree (p : ℕ) [Fact p.Prime] [CharP K p] {σ : Type} {x : σ → R}
    (hx : ∀ i, x i ∈ Φ.space 1) (Q : MvPolynomial σ (WittVector p K)) :
    number_field_height_closure.eval_witt_constant_coeff p K x Q ∈ Φ.space Q.totalDegree := by
  classical
  rw [number_field_height_closure.eval_witt_constant_coeff, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => Φ.mono (le_totalDegree hd) ?_
  simpa [Finsupp.sum] using Φ.mul_mem (algebraMap_mem_space_zero Φ _)
    (prod_mem_space_of_mem_space Φ d.support _ _ fun i _ => power_in_scaled_space Φ (hx i) (d i))

private theorem pderiv_total_degree_le_coeff_nat_abs_norm {σ S : Type} [CommRing S] (i : σ) (P : MvPolynomial σ S) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

end Degree

section Edge

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H g : ℕ} {Φ : number_field_height_closure.filtered_ring K R s H} {y : R} {ξ : Fin s → R}

private theorem pderiv_elim_mem_space_g_sub_one (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (o : Option (Fin s)) :
    number_field_height_closure.eval_witt_constant_coeff p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.space (g - 1) := by
  refine Φ.mono ?_ (aeval_mem_space_totalDegree Φ p (fun o => ?_) _)
  · have := pderiv_total_degree_le_coeff_nat_abs_norm o E.P
    have := E.total_degree_lt
    omega
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i

theorem left_component_mem_space (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (hg : 0 < g) :
    E.implicit_function_jacobian_i0 ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.1 (pderiv_elim_mem_space_g_sub_one E (some E.i₀))))
  omega

theorem right_component_mem_space (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) (hg : 0 < g) :
    E.implicit_function_jacobian_none ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.2 (pderiv_elim_mem_space_g_sub_one E none)))
  omega

omit [CharP K p] in
theorem components_product_eq_one (E : number_field_height_closure.implicit_function_data_number_field_height_closure p K Φ g y ξ) :
    E.implicit_function_jacobian_i0 * E.implicit_function_jacobian_none = 1 := by
  simp only [number_field_height_closure.implicit_function_data_number_field_height_closure.implicit_function_jacobian_i0, number_field_height_closure.implicit_function_data_number_field_height_closure.implicit_function_jacobian_none]
  linear_combination
    (E.u' * number_field_height_closure.eval_witt_constant_coeff p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.eval_witt_eq_one +
      E.val_2

end Edge

section Weight

variable (p : ℕ) [Fact p.Prime]

theorem weight_monotone_in_weights {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v)
    (b : σ →₀ ℕ) : Finsupp.weight w b ≤ Finsupp.weight w' b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem weight_eq_sum_2 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

omit [Fact p.Prime] in
theorem weight_i_le_weight_total {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) :
    number_field_height_closure.modified_weight p i v ≤ number_field_height_closure.secondary_exponent p v := by
  unfold number_field_height_closure.modified_weight number_field_height_closure.secondary_exponent
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

private theorem coefficient_le_total_weight {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (number_field_height_closure.secondary_exponent p) b := by
  have boolean_component_weight : 0 < number_field_height_closure.secondary_exponent p v :=
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [weight_eq_sum_2]
  calc b v ≤ b v * number_field_height_closure.secondary_exponent p v := Nat.le_mul_of_pos_right _ boolean_component_weight
    _ ≤ ∑ u, b u * number_field_height_closure.secondary_exponent p u :=
      Finset.single_le_sum (f := fun u => b u * number_field_height_closure.secondary_exponent p u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)

theorem weight_bounded_set_finite_substitution_coefficient_estimates (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((coefficient_le_total_weight p b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell

variable (p : ℕ) [Fact p.Prime] {s m : ℕ}

def weight_condition_substitution_coefficient_estimates (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
      w₀ ≤ Finsupp.weight (number_field_height_closure.secondary_exponent p) b + y * p ^ m

variable (l : ℕ)

omit [Fact p.Prime] in
theorem weight_condition_monotone_y {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : weight_condition_substitution_coefficient_estimates p l y w₀ b) :
    weight_condition_substitution_coefficient_estimates p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem weight_condition_satisfied_large_y {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀) : weight_condition_substitution_coefficient_estimates p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ w₀ :=
      (weight_monotone_in_weights (weight_i_le_weight_total p i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hl : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem counting_shifted_bound {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀) (hc : ¬ weight_condition_substitution_coefficient_estimates p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ weight_condition_substitution_coefficient_estimates p l y w₀ b ∧ ¬ weight_condition_substitution_coefficient_estimates p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, weight_condition_substitution_coefficient_estimates p l y w₀ b := ⟨_, weight_condition_satisfied_large_y p l hb⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex (weight_condition_satisfied_large_y p l hb), Nat.find_spec hex,
    Nat.find_min hex ?_⟩
  · by_contra h
    exact hc (weight_condition_monotone_y p l (not_lt.1 h) (Nat.find_spec hex))
  · by_contra h
    exact hc (weight_condition_monotone_y p l (by omega) (Nat.find_spec hex))

omit [Fact p.Prime] in
theorem bound_on_w0_in_terms_of_powers {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : weight_condition_substitution_coefficient_estimates p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have total_coeff_degree (i : Fin s) : Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + c) * p ^ m := by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℕ) : ℤ) ≤
        (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have existence_special_eigenvector (v : Fin s × Fin m) :
      number_field_height_closure.secondary_exponent p v ≤ m * ∑ i, number_field_height_closure.modified_weight p i v := by
    rw [show ∑ i, number_field_height_closure.modified_weight p i v = p ^ ((v.2 : ℕ) + 1) by simp [number_field_height_closure.modified_weight]]
    exact Nat.mul_le_mul_right _ v.2.isLt
  have hwt : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤
      m * ∑ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b := by
    refine (weight_monotone_in_weights existence_special_eigenvector b).trans_eq ?_
    simp only [weight_eq_sum_2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : ∑ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => total_coeff_degree i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (number_field_height_closure.secondary_exponent p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
