module

public import Proofs.integer_representable

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : growth_class_entropy_decomposition_determinant_2}

omit [∀ v, Fintype (X v)] in
theorem subexponential_approximation.maps_to_zero {S : (∀ v, X v) → ℚ} (h : subexponential_approximation O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, morphism_evaluation_at_points⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have h_submodule_pow_le : power_2 (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [power_2]
  have hz := morphism_evaluation_at_points fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [h_submodule_pow_le] at hz
  simp only [sign_type_apply, tensor_contraction, mul_zero, power_2, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem order_dual_growth_bound_order_dual_approximation_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : subexponential_approximation O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.lift_chain_structure fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (power_2 k S) (power_2 k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := sum_abs_nonneg_summation_exp_bounds T
  refine ⟨r + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (growth_class_entropy_decomposition_determinant_2.lift_chain_structure.loc_scale (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have transition_matrix_existence : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (integral_k_variable_approximation _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((pow_le_exp_mul ht k).trans (by gcongr; linarith))
    rw [card_pi_fin_arrow, Nat.cast_pow]
    refine (pow_le_exp_mul hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem eventually_proj_converges.order_add_fibered_T {S T R : (∀ v, X v) → ℚ} (hA : eventually_proj_converges T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : subexponential_approximation O S T) : subexponential_approximation O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := order_dual_growth_bound_order_dual_approximation_2 hT h0 h
  have hρ := sum_abs_nonneg_summation_exp_bounds R
  refine subexponential_approximation.integral_convergence_criterion_polynomial hTR (r + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding R) (by linarith)).and_2_x
    ((O.eventually_dominated_bound 1).and_2_x (O.eventually_dominated_bound (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := approximation_property_entropy_decomposition_determinant_3.bind_2 (θ := θ) (acc := 0) (S := power_2 n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => approximating_set n k S R)
    (c := fun _ => θ) (fun x => by simp [sum_over_cardinality_layers, mul_sum])
    fun k => hA.disjoint_support_cardinality_layer_bound hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (linear_le_exp_summation_exp_bounds_2 (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem finite_sum_integral {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem order_sum_disjoint_support {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (nonconstant_ideal : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (image_in_domain : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, subexponential_approximation O (S i) (T i)) :
    subexponential_approximation O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, subexponential_approximation O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact subexponential_approximation.integral_subrelation_of_dominates (finite_sum_integral _ (hint _)) (by simpa using approximation_data_structure_inner_product_convergence.id_2 _)
    | insert j s hj ih =>
      refine ih.trans (finite_sum_integral _ (hint _)) ?_
      have h_prod_bound : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := finite_sum_integral univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_prod_bound] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_prod_bound,
        piecewise_eq_of_notMem _ _ _ hj]
      refine eventually_proj_converges.order_add_fibered_T ⟨fun v x => μ v x = some j, image_in_domain j, fun x hx v frame_derivative_formula => ?_⟩ (hT j).1 (hT j).2
        (finite_sum_integral _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((image_in_domain i x hx v).symm.trans frame_derivative_formula))
      · exact Option.some_ne_none j (frame_derivative_formula.symm.trans (nonconstant_ideal i x hx v))
  simpa using key univ

def weighted_indicator_product {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem fiber_indicator_is_integral : integer_representable (weighted_indicator_product o g S) S :=
  integer_representable.sub_2 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [weighted_indicator_product, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem fiber_indicator_support_option {z : ∀ v, Option ι × A v} (h : weighted_indicator_product o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun frame_derivative_formula => h (ite_eq_right fun cubic_diophantine_bound_for_helper_fn => frame_derivative_formula (cubic_diophantine_bound_for_helper_fn v))

theorem fiber_indicator_full_option (a : ∀ v, A v) : weighted_indicator_product o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem order_sum_fintype_product {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, subexponential_approximation O (S i) (T i)) : subexponential_approximation O (∑ i, S i) (singletons_iInf T) := by
  have hD : Integral (singletons_iInf T) := Integral.singletons_iInf fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact subexponential_approximation.integral_subrelation_of_dominates hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => weighted_indicator_product none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => weighted_indicator_product (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => fiber_indicator_is_integral.to_function_integral (hT i).1
  have back : ∀ i, approximation_data_structure_inner_product_convergence (T i) (T' i) := fun i =>
    approximation_data_structure_inner_product_convergence.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', fiber_indicator_full_option, Function.update_self]
  have main : subexponential_approximation O (∑ i, S' i) (∑ i, T' i) :=
    order_sum_disjoint_support (fun _ z => z.1) (fun i => fiber_indicator_is_integral.to_function_integral (hS i))
      (fun i => ⟨hT' i, (back i).map_ne_zero_2 (hT i).2⟩) (fun _ _ => fiber_indicator_support_option) (fun _ _ => fiber_indicator_support_option)
      fun i => ((h i).subrelation_via_subordinate_and_dominates (hT' i) (back i)).approx_le_add_right (hT' i) fiber_indicator_is_integral.residue_map_abbrev
  refine (main.subrelation_via_subordinate_and_dominates hD (approximation_data_structure_inner_product_convergence.divisible_sum fun i => fiber_indicator_is_integral.residue_map_abbrev)).approx_le_add_right hD ?_
  refine approximation_data_structure_inner_product_convergence.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', fiber_indicator_full_option]

theorem order_sum_fintype_product_no_hS {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, subexponential_approximation O (S i) (T i)) :
    subexponential_approximation O (∑ i, S i) (singletons_iInf T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := integral_scalar_existence (eval_at_o u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (order_sum_fintype_product (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).B_smul_left q).B_smul_left (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem order_add_fibered_T {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : subexponential_approximation O S (add_params (constant_on_finset_indicator (A := Fin J) univ) T)) (h' : subexponential_approximation O S' (add_params (constant_on_finset_indicator (A := Fin J') univ) T)) :
    subexponential_approximation O (S + S') (add_params (constant_on_finset_indicator (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, subexponential_approximation O R (add_params (constant_on_finset_indicator (A := Fin 0) univ) T) → R = 0 := fun hR =>
    subexponential_approximation.maps_to_zero (Subsingleton.elim (add_params (constant_on_finset_indicator (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := order_sum_fintype_product_no_hS (S := fun b => cond b S S') (T := fun b => add_params (constant_on_finset_indicator (A := A b) univ) T)
    (fun b => ⟨(basis_element_integral _).add_params hT, mul_ne_zero_2 (basis_element_nonzero_entropy_decomposition_determinant _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.subrelation_via_subordinate_and_dominates ((basis_element_integral _).add_params hT) (integer_representable.residue_map_abbrev ?_)
  obtain ⟨D, hD, hres⟩ := exists_decomposition_entropy_decomposition_determinant fun b => add_params (constant_on_finset_indicator (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).exists_sum_over_fintype
  have hsplit : singletons_iInf (fun b => add_params (constant_on_finset_indicator (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (integer_representable.growth_bound_finset_sum fun p : Σ b, A b => hRT p.1 p.2).trans ((card_mono_eq univ (by simp [A])).add_params (integer_representable.id_2 T))

end OrderDual

end entropy_decomposition_determinant
