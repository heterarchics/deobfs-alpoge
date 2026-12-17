module
public import Proofs.height_counting_props

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Filter

namespace evaluation_bounds_and_jacobian

theorem eventually_property_holds_for_polynomials {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, main_estimates_and_descent g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem finite_set_of_polynomials_with_property (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | main_estimates_and_descent e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_nat_degree_bound : ∀ H : MvPolynomial σ ℤ, main_estimates_and_descent e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, main_estimates_and_descent e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_apply_8 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound H' h_apply_8 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem rational_function_clears_denominator (g : lie_adjoint_and_bilinear_forms) :
    ∃ (D : ℚ) (G : MvPolynomial (Fin 2) ℤ), D ≠ 0 ∧ map (Int.castRingHom ℚ) G = C D * g := by
  classical
  let N : ℕ := ∏ m ∈ g.support, (g.coeff m).den
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun m _ => by exact_mod_cast (g.coeff m).den_nz
  refine ⟨N, ∑ m ∈ g.support, monomial m (((N / (g.coeff m).den : ℕ) : ℤ) * (g.coeff m).num), hN, ?_⟩
  ext m
  simp only [map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · have hd : (g.coeff m).den ∣ N := Finset.dvd_prod_of_mem _ hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd (by exact_mod_cast (g.coeff m).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (g.coeff m)]
    ring
  · rw [notMem_support_iff.1 hm, mul_zero]

theorem aeval_int_to_rat_coercion (p : Fin 2 → ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (fun t => (p t : ℚ)) Q = ((eval p Q : ℤ) : ℚ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [map_intCast]
  | add q r hq hr => simp only [map_add, Int.cast_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, aeval_X, eval_X, Int.cast_mul, hq]

theorem eval_commutes_int_cast (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    ((eval ![z.1, z.2] Q : ℤ) : ℚ) = eval ![(z.1 : ℚ), (z.2 : ℚ)] (map (Int.castRingHom ℚ) Q) := by
  have existence_special_eigenvector : ![(z.1 : ℚ), (z.2 : ℚ)] = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    fin_cases t <;> rfl
  rw [existence_special_eigenvector, ← aeval_int_to_rat_coercion, eval_map, aeval_def, algebraMap_int_eq]

theorem eval_bound_by_coeff_sum_evaluation_bounds_and_jacobian (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    |((eval ![z.1, z.2] Q : ℤ) : ℝ)| ≤
      (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) * S_bound z ^ (Q.support.sup fun m => m 0 + m 1) := by
  have h1 : |(z.1 : ℝ)| ≤ S_bound z := by unfold S_bound; linarith [abs_nonneg (z.2 : ℝ)]
  have h2 : |(z.2 : ℝ)| ≤ S_bound z := by unfold S_bound; linarith [abs_nonneg (z.1 : ℝ)]
  have hs : 1 ≤ S_bound z := by unfold S_bound; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  rw [eval_eq', Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.cast_mul, abs_mul, Int.cast_prod, Fin.prod_univ_two]
  gcongr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, abs_mul, abs_pow]
  calc |(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1 ≤ S_bound z ^ m 0 * S_bound z ^ m 1 := by gcongr
    _ = S_bound z ^ (m 0 + m 1) := (pow_add _ _ _).symm
    _ ≤ S_bound z ^ (Q.support.sup fun m => m 0 + m 1) :=
      pow_le_pow_right₀ hs (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m           1) hm)

theorem logHeight_bound_by_abs (n : ℤ) {A s : ℝ} {D : ℕ} (hA : 0 ≤ A) (hs : 1 ≤ s)
    (h : |(n : ℝ)| ≤ A * s ^ D) : logHeight₁ (n : ℚ) ≤ Real.log (1 + A) + D * Real.log s := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast]
  have h_pow : 1 ≤ s ^ D := one_le_pow₀ hs
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log hpos ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (n : ℝ)]

theorem pderiv_rename_injection_zero {σ ν : Type} (j : ν) (P : MvPolynomial σ ℤ) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]

theorem finite_place_integer_unit (w : FinitePlace ℚ) (n : ℤ) : w (n : ℚ) = 1 ∨ w ((n : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun a b => map_add_le_max w a b
  have hle : ∀ k : ℤ, w (k : ℚ) ≤ 1 := fun k =>
    hna.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  by_contra h
  push_neg at h
  have h0 : w (n : ℚ) < 1 := lt_of_le_of_ne (hle n) h.1
  have h1 : w ((n : ℚ) + 1) < 1 := lt_of_le_of_ne (by exact_mod_cast hle (n + 1)) h.2
  have h2 := map_add_le_max w ((n : ℚ) + 1) (-(n : ℚ))
  rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.2 (max_lt h1 h0))

theorem product_formula_log_absolute_value (q : ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v q) = Real.log |(q : ℝ)| := by
  rw [Fintype.sum_unique]
  have boolean_component_weight : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
  rw [boolean_component_weight, InfinitePlace.mult, if_pos Rat.isReal_infinitePlace, Rat.infinitePlace_apply]
  simp

theorem jacobian_determinant_two_variable {x : Fin 2 ⊕ Fin 4 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ} (I : Fin 2 → Fin 2 ⊕ Fin 4)
    (boolean_component_weight : ∀ s t, v s (I t) = if s = t then 1 else 0) : cauchy_determinant x v I = 1 / (x (I 0) * x (I 1)) := by
  unfold cauchy_determinant
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, boolean_component_weight]
  simp
  ring

def preimage_coeff (G₁ G₂ : MvPolynomial (Fin 2) ℤ) : Fin 4 → MvPolynomial (Fin 2) ℤ := ![X 0 + 1, X 1 + 1, G₁, G₂]

def unit_graph_submodule (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (j : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 4) ℤ :=
  X (Sum.inr j) - rename Sum.inl (P j)

def lift (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 ⊕ Fin 4 → ℚ :=
  Sum.elim (fun t => ((eval ![z.1, z.2] (X t) : ℤ) : ℚ)) fun j => ((eval ![z.1, z.2] (P j) : ℤ) : ℚ)

def constant_one_map (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ := fun s =>
  Sum.elim (fun t => if s = t then 1 else 0) fun j => ((eval ![z.1, z.2] (pderiv s (P j)) : ℤ) : ℚ)

theorem aeval_rename_eq_eval_evaluation_bounds_and_jacobian (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (lift P z) (rename Sum.inl Q) = ((eval ![z.1, z.2] Q : ℤ) : ℚ) := by
  have h : lift P z ∘ Sum.inl = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    simp [lift]
  rw [aeval_rename, h, aeval_int_to_rat_coercion]

theorem jacobian_condition_holds (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    trivial_square_zero_spec (unit_graph_submodule P) (lift P z) (constant_one_map P z) := by
  refine ⟨fun i => ?_, ?_, fun s t => rfl, fun s i => ?_⟩
  · rw [unit_graph_submodule, map_sub, aeval_rename_eq_eval_evaluation_bounds_and_jacobian, aeval_X]
    simp [lift]
  · have h : (Matrix.of fun i j => aeval (lift P z) (pderiv (Sum.inr j) (unit_graph_submodule P i))) = 1 := by
      ext i j
      simp [unit_graph_submodule, pderiv_rename_injection_zero, pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h, Matrix.det_one]
    exact one_ne_zero
  · rw [Fintype.sum_sum_type]
    simp only [unit_graph_submodule, map_sub, pderiv_X, pderiv_rename_injection_zero,
      pderiv_rename Sum.inl_injective, aeval_rename_eq_eval_evaluation_bounds_and_jacobian, constant_one_map]
    simp [Pi.single_apply]

end evaluation_bounds_and_jacobian

open evaluation_bounds_and_jacobian in
theorem main_theorem_hilbert_irreducibility_main_2 : evaluation_bounds_and_jacobian := by
  intro e natural_params_struct h_remaining_2 g₁ g₂ ε hε
  set is_isomorphism_data : lie_adjoint_and_bilinear_forms := pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂ with h_not_le_2
  by_cases j_squared_eq_neg_one : is_isomorphism_data = 0
  · refine ⟨1, 0, one_ne_zero, fun z _ => ?_⟩
    rw [j_squared_eq_neg_one]
    simp [val, ev]
  have hg₁ : g₁ ≠ 0 := fun h => j_squared_eq_neg_one (by simp [h_not_le_2, h])
  have hg₂ : g₂ ≠ 0 := fun h => j_squared_eq_neg_one (by simp [h_not_le_2, h])
  obtain ⟨D₁, G₁, obtain_extra, hG₁⟩ := rational_function_clears_denominator g₁
  obtain ⟨D₂, G₂, d_bound, hG₂⟩ := rational_function_clears_denominator g₂
  set P := preimage_coeff G₁ G₂ with hP
  let Q : Fin 2 ⊕ Fin 4 → MvPolynomial (Fin 2) ℤ := Sum.elim X P
  let A : Fin 2 ⊕ Fin 4 → ℝ := fun l => ∑ m ∈ (Q l).support, |((Q l).coeff m : ℝ)|
  let Dg : Fin 2 ⊕ Fin 4 → ℕ := fun l => (Q l).support.sup fun m => m 0 + m 1
  set K₁ : ℝ := ∑ l, Real.log (1 + A l) with hK₁
  set approximation_admissibility : ℕ := ∑ l, Dg l with h_diff_det_2
  have hA : ∀ l, 0 ≤ A l := fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_nonneg_10 : 0 ≤ K₁ := Finset.sum_nonneg fun l _ => Real.log_nonneg (by linarith [hA l])
  obtain ⟨g, h_exponent_ge_six, hgB, h_coeff_eq_2⟩ : ∃ g : ℕ, 6 ≤ g ∧ (∀ i, main_estimates_and_descent g (unit_graph_submodule P i)) ∧ (approximation_admissibility : ℝ) ≤ ε * (g + 1) := by
    obtain ⟨g, h1, h2, h3⟩ := ((eventually_ge_atTop 6).and ((eventually_all.2 fun i =>
      eventually_property_holds_for_polynomials (unit_graph_submodule P i)).and (eventually_ge_atTop ⌈(approximation_admissibility : ℝ) / ε⌉₊))).exists
    refine ⟨g, h1, h2, ?_⟩
    have h4 : (approximation_admissibility : ℝ) / ε ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    rw [div_le_iff₀ hε] at h4
    nlinarith
  have hS := finite_set_of_polynomials_with_property (Fin 2) (e g)
  classical
  set E : lie_adjoint_and_bilinear_forms := ∏ R ∈ hS.toFinset.filter (· ≠ 0), map (Int.castRingHom ℚ) R with hE
  set H : lie_adjoint_and_bilinear_forms := g₁ * g₂ * is_isomorphism_data * E with hH
  set K₀ : ℝ := (natural_params_struct g (Module.finrank ℚ ℚ) : ℝ) * (1 + Real.log |(discr ℚ : ℝ)|) with hK₀
  have h_e4_nonzero : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun R hR h =>
    (Finset.mem_filter.1 hR).2 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  refine ⟨H, Real.exp (K₁ + K₀), ?_, fun z hz => ?_⟩
  · simp only [hH]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) j_squared_eq_neg_one) h_e4_nonzero
  set pt : Fin 2 → ℚ := ![(z.1 : ℚ), (z.2 : ℚ)] with existence_special_eigenvector
  have complex_sign_to_zmod2 : ∀ f : lie_adjoint_and_bilinear_forms, val f z = eval pt f := fun f => rfl
  rw [complex_sign_to_zmod2] at hz
  simp only [hH, map_mul] at hz
  obtain ⟨⟨⟨inner_decomp, h_nested_obtain⟩, j_eq_inv_mul⟩, he_apply⟩ := by
    simpa only [mul_ne_zero_iff] using hz
  set x := lift P z with hx
  set v := constant_one_map P z with boolean_component_weight
  have hcard : Fintype.card (Fin 2 ⊕ Fin 4) ≤ g := by simp; omega
  rcases h_remaining_2 g (Fin 2) (Fin 4) (unit_graph_submodule P) hcard hgB ℚ x v (jacobian_condition_holds P z) with
    ⟨R, r_nonneg, hRb, hR⟩ | cubic_diophantine_bound_for_helper_fn
  ·
    exfalso
    apply he_apply
    simp only [hE, map_prod]
    refine Finset.prod_eq_zero (i := R) (Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hRb, r_nonneg⟩) ?_
    have h : aeval (x ∘ Sum.inl) R = aeval (lift P z) (rename Sum.inl R) := by
      rw [aeval_rename]
    rw [h, aeval_rename_eq_eval_evaluation_bounds_and_jacobian] at hR
    rw [existence_special_eigenvector, ← eval_commutes_int_cast]
    exact_mod_cast hR
  have h_group : ∀ (G : MvPolynomial (Fin 2) ℤ) (D : ℚ) (g' : lie_adjoint_and_bilinear_forms), map (Int.castRingHom ℚ) G = C D * g' →
      ((eval ![z.1, z.2] G : ℤ) : ℚ) = D * eval pt g' ∧
      ∀ s, ((eval ![z.1, z.2] (pderiv s G) : ℤ) : ℚ) = D * eval pt (pderiv s g') := by
    intro G D g' hG
    refine ⟨by rw [eval_commutes_int_cast, hG]; simp [existence_special_eigenvector], fun s => ?_⟩
    rw [eval_commutes_int_cast, ← pderiv_map, hG, pderiv_C_mul]
    simp [existence_special_eigenvector]
  obtain ⟨h_obtain_2, h_aux_result_5⟩ := h_group G₁ D₁ g₁ hG₁
  obtain ⟨galois_witness, h_g2_result⟩ := h_group G₂ D₂ g₂ hG₂
  let a : InfinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun _ => ![Sum.inr 2, Sum.inr 3]
  have a_sq_le_j : cauchy_determinant x v ![Sum.inr 2, Sum.inr 3] = eval pt is_isomorphism_data / (eval pt g₁ * eval pt g₂) := by
    have e₁ : ∀ s, v s (Sum.inr 2) = D₁ * eval pt (pderiv s g₁) := fun s => h_aux_result_5 s
    have e₂ : ∀ s, v s (Sum.inr 3) = D₂ * eval pt (pderiv s g₂) := fun s => h_g2_result s
    have f₁ : x (Sum.inr 2) = D₁ * eval pt g₁ := h_obtain_2
    have f₂ : x (Sum.inr 3) = D₂ * eval pt g₂ := galois_witness
    have h_index_set_def : eval pt is_isomorphism_data = eval pt (pderiv 0 g₁) * eval pt (pderiv 1 g₂) -
        eval pt (pderiv 1 g₁) * eval pt (pderiv 0 g₂) := by
      rw [h_not_le_2, map_sub, map_mul, map_mul]
    unfold cauchy_determinant
    rw [Matrix.det_fin_two]
    show v 0 (Sum.inr 2) / x (Sum.inr 2) * (v 1 (Sum.inr 3) / x (Sum.inr 3)) -
      v 0 (Sum.inr 3) / x (Sum.inr 3) * (v 1 (Sum.inr 2) / x (Sum.inr 2)) = _
    rw [e₁, e₁, e₂, e₂, f₁, f₂, h_index_set_def]
    field_simp
  let c : FinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun w t =>
    if w (x (Sum.inl t)) = 1 then Sum.inl t else (![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t
  have coord_i_le_k_sq : ∀ s t : Fin 2, v s ((![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t) =
      if s = t then 1 else 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp [boolean_component_weight, constant_one_map, hP, preimage_coeff, pderiv_X, Pi.single_apply, Derivation.map_one_eq_zero]
  have hvc : ∀ w s t, v s (c w t) = if s = t then 1 else 0 := by
    intro w s t
    by_cases h : w (x (Sum.inl t)) = 1
    · simp only [c, if_pos h]
      rfl
    · simp only [c, if_neg h]
      exact coord_i_le_k_sq s t
  have hunit : ∀ (w : FinitePlace ℚ) (t : Fin 2), w (x (c w t)) = 1 := by
    intro w t
    simp only [c]
    split_ifs with h
    · exact h
    · have h' := (finite_place_integer_unit w (![z.1, z.2] t)).resolve_left (by simpa [hx, lift] using h)
      fin_cases t <;> simpa [hx, lift, hP, preimage_coeff] using h'
  have height_sum_bound_3 : ∀ w, cauchy_determinant x v (c w) = 1 / (x (c w 0) * x (c w 1)) := fun w =>
    jacobian_determinant_two_variable (c w) (hvc w)
  have hxc : ∀ w t, x (c w t) ≠ 0 := fun w t h => by
    have := hunit w t
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hsum := cubic_diophantine_bound_for_helper_fn a c (fun _ => by
      rw [a_sq_le_j]; exact div_ne_zero j_eq_inv_mul (mul_ne_zero inner_decomp h_nested_obtain))
    (fun w => by rw [height_sum_bound_3]; exact one_div_ne_zero (mul_ne_zero (hxc w 0) (hxc w 1)))
  have hframe : bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a c =
      Real.log |((eval pt is_isomorphism_data / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    simp only [bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2]
    rw [finsum_eq_zero_of_forall_eq_zero fun w => ?_, add_zero]
    · simp only [a]
      rw [a_sq_le_j, product_formula_log_absolute_value]
    · have kernel_nonzero : ¬ ∃ i, w (x (c w i)) ≠ 1 := by
        push_neg
        exact hunit w
      rw [if_neg kernel_nonzero, height_sum_bound_3, map_div₀, map_one, map_mul, hunit w 0, hunit w 1]
      simp
  rw [hframe, ← hK₀] at hsum
  have hs1 : 1 ≤ S_bound z := by unfold S_bound; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  have hL : 0 ≤ Real.log (S_bound z) := Real.log_nonneg hs1
  have hxQ : ∀ l, x l = ((eval ![z.1, z.2] (Q l) : ℤ) : ℚ) := by
    rintro (t | j) <;> rfl
  have h_approx_bound_10 : ∑ l, logHeight₁ (x l) ≤ K₁ + approximation_admissibility * Real.log (S_bound z) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ l, (Real.log (1 + A l) + Dg l * Real.log (S_bound z)) :=
          Finset.sum_le_sum fun l _ => by
            rw [hxQ]
            exact logHeight_bound_by_abs _ (hA l) hs1 (eval_bound_by_coeff_sum_evaluation_bounds_and_jacobian (Q l) z)
      _ = K₁ + approximation_admissibility * Real.log (S_bound z) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hK₁, h_diff_det_2, Nat.cast_sum]
  have hgp : (0 : ℝ) < g + 1 := by positivity
  have log_bound : Real.log |((eval pt is_isomorphism_data / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| ≤
      K₁ + K₀ + ε * Real.log (S_bound z) := by
    have h1 : (1 / (g + 1 : ℝ)) * ∑ l, logHeight₁ (x l) ≤ K₁ + ε * Real.log (S_bound z) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hgp]
      have hg0 : (0 : ℝ) ≤ g := by positivity
      nlinarith [mul_nonneg h_nonneg_10 hg0, mul_nonneg (sub_nonneg.2 h_coeff_eq_2) hL]
    linarith
  have hq : (0 : ℝ) < |((eval pt is_isomorphism_data / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast div_ne_zero j_eq_inv_mul (mul_ne_zero inner_decomp h_nested_obtain)
  have hgg : (0 : ℝ) < |((eval pt g₁ * eval pt g₂ : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast mul_ne_zero inner_decomp h_nested_obtain
  have exp_nilpotent_intertiner : Real.exp (K₁ + K₀ + ε * Real.log (S_bound z)) = Real.exp (K₁ + K₀) * S_bound z ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm ε]
  rw [Real.log_le_iff_le_exp hq, exp_nilpotent_intertiner, Rat.cast_div, abs_div, div_le_iff₀ hgg] at log_bound
  simp only [complex_sign_to_zmod2, map_mul]
  exact log_bound

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
