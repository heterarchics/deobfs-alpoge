import Proofs.perm_invariant_triple_polynomials
import Proofs.bounded_complex_properties
import Proofs.bounded_predicate_tower
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_approximation_properties_2.valuation_growth_bounds_2
open Finset fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication (lattice_vector_bound peirce_condition combined_map_def has_rational_scaling discriminant_product_parametric_polynomial_construction_3 pp degree_sequence)
variable {R d : ℕ}

open MvPolynomial Matrix in
theorem rel (scalar_mul_preserves_valuation : K.bounded_rational_solution_existence_bounded_complex_field_properties) {σ : Type} [Fintype σ] (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) (x w : σ → ℚ) (h : ∑ i, w i * x i ≠ 0) :
    ∃ y : σ → ℤ, (∀ i, |y i| ≤ A 1 R) ∧ 0 < ∑ i, w i * y i ∧ (∀ l : σ → ℤ, (∀ i, |l i| ≤ R) → ∑ i, l i * x i = 0 → ∑ i, l i * y i = 0) ∧
      (∀ i j k, x i + x j = x k → y i + y j = y k) ∧ ∀ i j, x i = x j → y i = y j := by
  classical
  have o : 1 ≤ R := le_trans (by norm_num) b
  have i : ∀ l x : σ → ℚ, (fun i => (l i : ℂ)) ⬝ᵥ (fun i => (x i : ℂ)) = ((∑ i, l i * x i : ℚ) : ℂ) := fun l x => by simp [dotProduct]
  have j : ∀ x : σ → ℚ, eval (fun i => (x i : ℂ)) (∑ i, C (w i : ℂ) * X i) = ((∑ i, w i * x i : ℚ) : ℂ) := fun x => by simp
  obtain ⟨y, ⟨one_le_y_x, y2⟩, h_zero_set_cover⟩ := (scalar_mul_preserves_valuation σ R ((fun (l : σ → ℤ) i => ((l i : ℚ) : ℂ)) '' {l | (∀ i, |l i| ≤ R) ∧ ∑ i, l i * x i = 0}) b n (by
    rintro _ ⟨l, t, rfl⟩ j
    exact (show vanishing_ideal_cone_geometry R ((l j.1 : ℚ) : ℂ) by rw [Rat.cast_intCast]; exact tower_exp_and_integral_bounds.alpha_k_is_integer (t.1 _) o))).2 (∑ i, C (w i : ℂ) * X i)
    (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add]; exact o))
    ⟨x, by rintro _ ⟨l, t, rfl⟩; exact (i _ _).trans (by rw [t.2, Rat.cast_zero]), by rw [j]; exact_mod_cast h⟩
  obtain ⟨y, rfl⟩ : ∃ w : σ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  rw [j, Rat.cast_ne_zero] at h_zero_set_cover
  have def_delta_weighted_term : ∀ l : σ → ℤ, (∀ i, |l i| ≤ R) → ∑ i, l i * x i = 0 → ∑ i, l i * y i = 0 := fun l p q => by
    have := (i _ _).symm.trans (one_le_y_x _ ⟨l, ⟨p, q⟩, rfl⟩)
    exact_mod_cast this
  have h_self_of_nhds_2 : ∀ (i j k : σ) (ε : ℤ), ε = 0 ∨ ε = 1 → x i + ε * x j = x k → y i + ε * y j = y k := fun i j k ε p q => by
    have b : 65536 ≤ R := b
    have := def_delta_weighted_term (fun t => (if t = i then 1 else 0) + (if t = j then ε else 0) - if t = k then 1 else 0)
      (fun t => abs_le.2 (by split_ifs <;> omega)) (by simp [add_mul, sub_mul, sum_add_distrib, q])
    simpa [add_mul, sub_mul, sum_add_distrib, sub_eq_zero] using this
  have h_pred : ∀ i j k, x i + x j = x k → y i + y j = y k := fun i j k q => by simpa using h_self_of_nhds_2 i j k 1 (.inr rfl) (by simpa using q)
  have h_growth_bound_9 : ∀ i j, x i = x j → y i = y j := fun i j q => by simpa using h_self_of_nhds_2 i i j 0 (.inl rfl) (by simpa using q)
  obtain c | c := lt_or_gt_of_ne h_zero_set_cover
  · refine ⟨-y, by simpa using y2, by simpa using c, by simpa using def_delta_weighted_term, fun i j k q => ?_, by simpa using h_growth_bound_9⟩
    simp only [Pi.neg_apply, ← h_pred i j k q, neg_add]
  · exact ⟨y, y2, c, def_delta_weighted_term, h_pred, h_growth_bound_9⟩

theorem bounded_integer_coefficient_triple_system (scalar_mul_preserves_valuation : K.bounded_rational_solution_existence_bounded_complex_field_properties) (b : growth_param_conditions R) (n : d ≤ R) (T : Set (Fin d × Fin d × Fin d)) : ∃ (m s : ℕ) (e : Fin d → Fin d → ℕ),
    s ≤ A 4 R ∧ (∀ a j, e a j ≤ A 4 R) ∧ 0 < m ∧
    (∀ a b c, (a, b, c) ∈ T → ∀ j, e c j + s = e a j + e b j) ∧ (∀ π, peirce_condition T π → ∀ a j, e (π a) (π j) = e a j) ∧
    ∀ v : Fin d → ℂ, (∀ a b c, (a, b, c) ∈ T → v a + v b = v c) → ∀ a, ∑ j, e a j * v j = ∑ j, s * v j + m * v a := by
  classical
  obtain ⟨m, s, e, m0, e1, e2, g_inverse_lipschitz⟩ := lattice_vector_bound T
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := rel scalar_mul_preserves_valuation (σ := Option (Fin d × Fin d)) (tower_one_lower_bound b (j := 2)) (by
      simpa using ad b (filter_mul_step b (j := 0) n n) (ring_hom_agreement_on_vanishing_elements b (a := 1) (by norm_num))) (fun o => o.elim m fun p => e p.1 p.2 - s)
    (fun o => o.elim 1 fun _ => 0) (by simpa [Fintype.sum_option] using m0.ne')
  replace one_le_y_x : ∀ i, |y i| ≤ A 3 R := fun i => (one_le_y_x i).trans_eq (congrArg _ A_composition_law_bounded_growth_height_transcendence)
  replace y2 : 0 < y none := by simpa [Fintype.sum_option] using y2
  obtain ⟨m', hm⟩ := Int.eq_ofNat_of_zero_le y2.le
  obtain ⟨e', he⟩ : ∃ e : Fin d → Fin d → ℕ, ∀ a j, (e a j : ℤ) = A 3 R + y (some (a, j)) :=
    ⟨fun a j => Int.toNat _, fun a j => Int.toNat_of_nonneg (by linarith [(abs_le.1 (one_le_y_x (some (a, j)))).1])⟩
  refine ⟨m', A 3 R, e', A_monotone_lie_algebra_determinant_bounds (by norm_num), fun a j => le_trans ?_ (ad b (j := 3) le_rfl le_rfl), by omega, fun a b c t j => ?_,
    fun π t a j => Int.natCast_inj.1 ?_, fun v h a => ?_⟩
  · have := he a j
    have := (abs_le.1 (one_le_y_x (some (a, j)))).2
    omega
  · have := def_delta_weighted_term (some (a, j)) (some (b, j)) (some (c, j)) (by
      have : (e c j + s : ℚ) = e a j + e b j := by exact_mod_cast e1 a b c t j
      simp only [Option.elim]; linarith)
    have := he a j
    have := he b j
    have := he c j
    omega
  · rw [he, he, h_self_of_nhds_2 (some (π a, π j)) (some (a, j)) (by simp only [Option.elim, e2 π t])]
  have k : ∑ j, y (some (a, j)) • v j - y none • v a = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by_contra fun z => by
    have s1 : ∀ u : Fin d → ℚ, ∑ j, ((y (some (a, j)) : ℚ) - if j = a then (y none : ℚ) else 0) * u j =
      ∑ j, y (some (a, j)) * u j - y none * u a := fun u => by simp [sub_mul]
    obtain ⟨u, u1, double_submodule_via_product, -, triple_product_of_t_minus_one_is_zero, -⟩ := rel scalar_mul_preserves_valuation b ((Fintype.card_fin d).trans_le n) (fun j => φ (v j)) _ ((s1 _).trans_ne (by
      simp only [map_sub, map_sum, map_zsmul] at z
      simpa only [zsmul_eq_mul] using z))
    have t := g_inverse_lipschitz (fun j => u j) (fun a b c t => by exact_mod_cast triple_product_of_t_minus_one_is_zero a b c (by rw [← map_add, h a b c t])) a
    have t' : ∑ j, (e a j : ℚ) * u j = ∑ j, s * u j + m * u a := by exact_mod_cast t
    have := h_zero_set_cover (fun o => o.elim (-u a) fun p => if p.1 = a then u p.2 else 0) (by
      have l : (A 1 R : ℤ) ≤ A 2 R := Nat.cast_le.2 (A_monotone_lie_algebra_determinant_bounds (by norm_num))
      rintro (_ | p)
      · simpa using (u1 a).trans l
      · simp only [Option.elim]
        split_ifs
        exacts [(u1 _).trans l, by simp]) (by
      simp [Fintype.sum_option, Fintype.sum_prod_type, mul_sub, mul_comm (u _ : ℚ), t'])
    rw [s1] at double_submodule_via_product
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Option.elim, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true, mul_comm (u _)] at this
    have u4 : 0 < ∑ j, y (some (a, j)) * u j - y none * u a := by exact_mod_cast double_submodule_via_product
    linarith
  simp only [zsmul_eq_mul, hm, Int.cast_natCast, sub_eq_zero] at k
  simp only [← Int.cast_natCast (R := ℂ) (e' _ _), he, Int.cast_add, Int.cast_natCast, add_mul, sum_add_distrib, k]

open Polynomial
variable {K : Type} [CommRing K] {k a c : ℕ} {p : ℕ → K → Prop} {u v : K}
structure valuation_structure_valuation_growth_bounds_2 (k : ℕ) (p : ℕ → K → Prop) : Prop where
  mono : ∀ {a b u}, p a u → a ≤ b → p b u
  zero : p 0 0
  one : p 0 1
  neg : ∀ {a u}, p a u → p a (-u)
  add : ∀ {a u v}, p a u → p a v → p (a + 1) (u + v)
  mul : ∀ {a u v}, p a u → p a v → p (k * a + k) (u * v)
theorem valuation_structure_valuation_growth_bounds_2.height_sum_le_bounded_arithmetic_instances_3 (h : valuation_structure_valuation_growth_bounds_2 k p) {ι : Type} (s : Finset ι) {f : ι → K} (t : ∀ i, p a (f i)) : p (a + #s) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.mono h.zero (Nat.zero_le _)
  | cons i s n ih => rw [sum_cons, card_cons]; exact h.add (h.mono (t i) le_self_add) ih
theorem valuation_structure_valuation_growth_bounds_2.filter_mul_step (h : valuation_structure_valuation_growth_bounds_2 1 p) {b : ℕ} (t : p a u) (t' : p b v) (l : a < c := by omega) (l' : b < c := by omega) : p c (u * v) :=
  h.mono (h.mul (h.mono t (le_max_left a b)) (h.mono t' (le_max_right a b))) (by omega)
theorem valuation_structure_valuation_growth_bounds_2.sub_2 (h : valuation_structure_valuation_growth_bounds_2 k p) (t : p a u) (t' : p a v) : p (a + 1) (u - v) := sub_eq_add_neg u v ▸ h.add t (h.neg t')
theorem valuation_structure_valuation_growth_bounds_2.height_prod_le (h : valuation_structure_valuation_growth_bounds_2 1 p) {ι : Type} (s : Finset ι) {f : ι → K} (t : ∀ i, p a (f i)) : p (a + #s) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.mono h.one (Nat.zero_le _)
  | cons i s n ih => rw [prod_cons, card_cons]; exact h.filter_mul_step (t i) ih
theorem valuation_structure_valuation_growth_bounds_2.probability_x (h : valuation_structure_valuation_growth_bounds_2 1 p) {f : Fin d → K} (t : ∀ i, p a (f i)) : p (a + d) (∏ i, f i) := by simpa using h.height_prod_le univ t
theorem valuation_structure_valuation_growth_bounds_2.pow (h : valuation_structure_valuation_growth_bounds_2 1 p) (t : p a u) (n : ℕ) : p (a + n) (u ^ n) := by simpa using h.probability_x (d := n) fun _ => t
theorem valuation_structure_valuation_growth_bounds_2.ite_bound (h : valuation_structure_valuation_growth_bounds_2 k p) (t : p a u) (s : Prop) [Decidable s] : p a (if s then 1 else u) := by
  split_ifs; exacts [h.mono h.one a.zero_le, t]
theorem valuation_structure_valuation_growth_bounds_2.exp_lower_bound_H (h : valuation_structure_valuation_growth_bounds_2 k p) (l : k ≤ 6) : valuation_structure_valuation_growth_bounds_2 1 fun n => p (12 ^ n) := by
  have o : ∀ n, 1 ≤ 12 ^ n := fun n => Nat.one_le_pow _ _ (by norm_num)
  refine ⟨fun t l => h.mono t (Nat.pow_le_pow_right (by norm_num) l), h.mono h.zero (Nat.zero_le _), h.mono h.one (Nat.zero_le _),
    h.neg, fun {a _ _} s t => h.mono (h.add s t) ?_, fun {a _ _} s t => h.mono (h.mul s t) ?_⟩
  · have := o a; rw [pow_succ]; omega
  · have := o a; have := Nat.mul_le_mul_right (12 ^ a) l; rw [one_mul, pow_succ]; omega
def morphism_data_spectral_diophantine_framework (p : ℕ → K → Prop) (c : ℕ) (V : K[X]) : Prop := V.natDegree ≤ c ∧ ∀ i, p c (V.coeff i)
theorem valuation_structure_valuation_growth_bounds_2.C (h : valuation_structure_valuation_growth_bounds_2 k p) (t : p a u) : morphism_data_spectral_diophantine_framework p a (C u) := ⟨(natDegree_C u).trans_le a.zero_le, fun i => by
  rw [coeff_C]; split_ifs; exacts [t, h.mono h.zero a.zero_le]⟩
theorem valuation_structure_valuation_growth_bounds_2.X (h : valuation_structure_valuation_growth_bounds_2 k p) : morphism_data_spectral_diophantine_framework p 1 X := ⟨natDegree_X_le, fun _ => coeff_X (R := K) ▸ h.ite_bound (h.mono h.zero zero_le_one) _⟩
theorem valuation_structure_valuation_growth_bounds_2.p_lifts_to_ring (h : valuation_structure_valuation_growth_bounds_2 k p) : valuation_structure_valuation_growth_bounds_2 (k + 2) (morphism_data_spectral_diophantine_framework p) := by
  refine ⟨fun t l => ⟨t.1.trans l, fun i => h.mono (t.2 i) l⟩, C_0 (R := K) ▸ h.C h.zero, C_1 (R := K) ▸ h.C h.one,
    fun {_ u} t => ⟨(natDegree_neg u).trans_le t.1, fun i => coeff_neg u i ▸ h.neg (t.2 i)⟩, fun {a u v} s t => ⟨(natDegree_add_le_of_degree_le s.1 t.1).trans
      a.le_succ, fun i => coeff_add u v i ▸ h.add (s.2 i) (t.2 i)⟩, fun {a u v} s t => ?_⟩
  have l := natDegree_mul_le_of_le s.1 t.1
  rw [add_mul]
  refine ⟨by omega, fun i => ?_⟩
  obtain z | z := le_or_gt i (a + a)
  · rw [coeff_mul]
    exact h.mono (h.height_sum_le_bounded_arithmetic_instances_3 _ fun x => h.mul (s.2 _) (t.2 _)) (by rw [Nat.card_antidiagonal]; omega)
  · rw [coeff_eq_zero_of_natDegree_lt (l.trans_lt z)]
    exact h.mono h.zero (Nat.zero_le _)
theorem valuation_structure_valuation_growth_bounds_2.weight_function_sieve_bilinear_intersection_axioms (h : valuation_structure_valuation_growth_bounds_2 1 p) {r : Fin d → K} {z x : K} {e : Fin d → Fin d → ℕ} {s E : ℕ} (hr : ∀ j, p 0 (r j)) (hz : p 0 z) (hx : p 0 x)
    (he : ∀ a j, e a j ≤ E) (hs : s ≤ E) (l : E + 3 * d + 9 ≤ c) : p c (combined_map_def r z x e) ∧ p c (has_rational_scaling r z s) ∧ p c (discriminant_product_parametric_polynomial_construction_3 r z e s) := by
  have P : ∀ n, (∀ j, n j ≤ E) → p (2 + E + d) (pp r z n) := fun n t => h.probability_x fun j =>
    h.mono (h.pow (h.add (h.mono h.one zero_le_one) (h.filter_mul_step hz (hr j))) _) (Nat.add_le_add_left (t j) _)
  have G : ∀ x a, p 0 x → p (1 + d) (degree_sequence r x a) := fun x a t => h.probability_x fun j => h.ite_bound (h.sub_2 t (hr j)) _
  have Q : p (3 + E + 2 * d) (has_rational_scaling r z s) := h.filter_mul_step (P _ fun _ => hs) (h.probability_x fun a => G _ a (hr a))
  refine ⟨h.mono (h.height_sum_le_bounded_arithmetic_instances_3 (a := 4 + E + 2 * d) _ fun a => h.filter_mul_step (h.filter_mul_step (c := 3 + E + 2 * d) (P _ (he a)) (h.probability_x fun b => h.ite_bound (G _ b (hr b)) _))
    (G x a hx)) (by rw [card_fin]; omega), h.mono Q (by omega), h.filter_mul_step Q (h.probability_x fun a => h.probability_x fun b => h.ite_bound (h.sub_2 (P _ (he a)) (P _ (he b))) _)⟩

def sc_reaches_class (c : ℕ) (u : MvPolynomial (Fin d) ℤ) : Prop := ∀ (B : ℕ) (r : Fin d → ℂ), (∀ i, ‖r i‖ ≤ B) → ‖MvPolynomial.aeval r u‖ ≤ (B + 2) ^ c
theorem count_in_set : valuation_structure_valuation_growth_bounds_2 2 (sc_reaches_class (d := d)) := by
  have o : ∀ B : ℕ, (2 : ℝ) ≤ B + 2 := fun B => le_add_of_nonneg_left B.cast_nonneg
  have m : ∀ (B : ℕ) {a b : ℕ}, a ≤ b → (B + 2 : ℝ) ^ a ≤ (B + 2) ^ b := fun B _ _ => pow_le_pow_right₀ (one_le_two.trans (o B))
  refine ⟨fun t l B r h => (t B r h).trans (m B l), fun B r _ => by simp, fun B r _ => by simp, fun t B r h => by
    rw [map_neg, norm_neg]; exact t B r h, fun s t B r h => ?_, fun s t B r h => ?_⟩
  · rw [map_add, pow_succ]
    exact (norm_add_le_of_le (s B r h) (t B r h)).trans ((mul_two _).symm.trans_le (mul_le_mul_of_nonneg_left (o B) (by positivity)))
  · rw [map_mul, norm_mul]
    exact (mul_le_mul (s B r h) (t B r h) (norm_nonneg _) (by positivity)).trans ((pow_add ..).ge.trans (m B (by omega)))
theorem degree_bound_via_growth (b : growth_param_conditions R) (n : d ≤ R) {e : Fin d → Fin d → ℕ} {s : ℕ} (he : ∀ a j, e a j ≤ A 4 R) (hs : s ≤ A 4 R) :
    morphism_data_spectral_diophantine_framework (morphism_data_spectral_diophantine_framework sc_reaches_class) (12 ^ A 6 R) (combined_map_def (C ∘ C ∘ MvPolynomial.X) (C X) X e) ∧ morphism_data_spectral_diophantine_framework sc_reaches_class (12 ^ A 6 R) (has_rational_scaling (C ∘ (MvPolynomial.X : Fin d → _)) X s) ∧
      (discriminant_product_parametric_polynomial_construction_3 (C ∘ MvPolynomial.X) (X : (MvPolynomial (Fin d) ℤ)[X]) e s).natDegree ≤ 12 ^ A 6 R := by
  have l : A 4 R + 3 * d + 9 ≤ A 6 R := ad b (ad b le_rfl (filter_mul_step b (ring_hom_agreement_on_vanishing_elements b (by norm_num)) (base_three_property_automorphism_valuation_transfer n))) (ring_hom_agreement_on_vanishing_elements b (by norm_num))
  have x : ∀ j : Fin d, sc_reaches_class 1 (MvPolynomial.X j) := fun j B r h => by
    rw [MvPolynomial.aeval_X, pow_one]; exact (h j).trans (le_add_of_nonneg_right zero_le_two)
  have u := ((count_in_set (d := d)).p_lifts_to_ring.exp_lower_bound_H (by norm_num)).weight_function_sieve_bilinear_intersection_axioms (r := C ∘ MvPolynomial.X) (fun j => count_in_set.C (x j)) count_in_set.X count_in_set.X he hs l
  exact ⟨(((count_in_set (d := d)).p_lifts_to_ring.p_lifts_to_ring.exp_lower_bound_H le_rfl).weight_function_sieve_bilinear_intersection_axioms (r := C ∘ C ∘ MvPolynomial.X) (fun j => count_in_set.p_lifts_to_ring.C (count_in_set.C (x j))) (count_in_set.p_lifts_to_ring.C count_in_set.X) count_in_set.p_lifts_to_ring.X he hs l).1,
    u.2.1, u.2.2.1⟩
end fast_growing_bounds_algebraic.bounded_approximation_properties_2.valuation_growth_bounds_2
