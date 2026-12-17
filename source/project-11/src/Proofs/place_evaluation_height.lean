import Proofs.diophantine_approximation_2
import Proofs.place_sup_norm_bounds
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

namespace place_height_identities

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem infinite_place_on_integer (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem finite_place_nonneg_place_evaluation_on_integers (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem finite_place_integer_le_one_place_evaluation_on_integers (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
theorem infinite_place_vector_norm {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infinite_place_sup_norm_height_and_lattice_definitions w (fun i => (x i : K)) = sup_norm_integer_vector x := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions sup_norm_integer_vector
  simp only [infinite_place_on_integer]

theorem finprod_le_one_height_bounds_valuations {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem place_vector_bound {n : ℕ} (x : Fin n → ℤ) :
    height_product_height_and_lattice_definitions (fun i => (x i : K)) ≤ sup_norm_integer_vector x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ sup_norm_integer_vector x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (fun i => (x i : K)) ≤ 1 :=
    finprod_le_one_height_bounds_valuations (fun v => Real.iSup_nonneg fun i => finite_place_nonneg_place_evaluation_on_integers v _)
      fun v => Real.iSup_le (fun i => finite_place_integer_le_one_place_evaluation_on_integers v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun i => (x i : K)) ^ w.mult =
      sup_norm_integer_vector x ^ Module.finrank ℚ K := by
    simp only [infinite_place_vector_norm]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold height_product_height_and_lattice_definitions
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem mulHeight_eq_height_mulHeight {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    height_product_height_and_lattice_definitions x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem mulHeight_sum_elim_eq {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem galois_embedding_existence_place_evaluation_on_integers (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem orthogonal_vector_existence_place_height_identities {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ degree_weight_finsupp y ≤ degree_weight_finsupp x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, sieve_bound⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne sieve_bound.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, sieve_bound]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne sieve_bound, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, sieve_bound] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := mulHeight_sum_elim_eq hx
    unfold degree_weight_finsupp
    rw [mulHeight_eq_height_mulHeight hu0, mulHeight_eq_height_mulHeight hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem bound_propagation_with_factorial (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {binomial_gap_polynomial hy hL' hL matrix_entrywise_differentiable_analytic_growth_bounds_2 polynomial_automorphism_dynamics : ℝ} (hz : binomial_gap_polynomial ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + matrix_entrywise_differentiable_analytic_growth_bounds_2)) (h_hl_le_hl : hL' ≤ hL) (h_distance : 0 ≤ hL')
    (h_derivation_lift : 0 ≤ matrix_entrywise_differentiable_analytic_growth_bounds_2) (h_mult_jacobian : matrix_entrywise_differentiable_analytic_growth_bounds_2 ≤ C d * (1 + polynomial_automorphism_dynamics)) (hDF : 0 ≤ polynomial_automorphism_dynamics) :
    binomial_gap_polynomial ≤ complexity_bound_formula_polynomial_system_degree_bounds A C n R d t * (1 + hL + polynomial_automorphism_dynamics) := by
  have l_pos : 0 ≤ hL := h_distance.trans h_hl_le_hl
  have valuation_compat_2 : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + polynomial_automorphism_dynamics := by linarith
  have h_below_bound : 0 ≤ 1 + hL' + matrix_entrywise_differentiable_analytic_growth_bounds_2 := by linarith
  have h_growth_bound : 1 + hL' + matrix_entrywise_differentiable_analytic_growth_bounds_2 ≤ ((C d : ℝ) + 1) * (1 + hL + polynomial_automorphism_dynamics) := by
    nlinarith [mul_nonneg valuation_compat_2 l_pos]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_single_le_sum : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have sum_abs_nonneg : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h_factorial_ne_zero : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have reduce_polynomial_identity_to_S : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + polynomial_automorphism_dynamics))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + matrix_entrywise_differentiable_analytic_growth_bounds_2)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul h_single_le_sum h_growth_bound h_below_bound sum_abs_nonneg)
          (mul_nonneg (by positivity) h_below_bound) h_factorial_ne_zero
  have nonvanishing_log_representation : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + polynomial_automorphism_dynamics) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + polynomial_automorphism_dynamics) := le_mul_of_one_le_right h_factorial_ne_zero hB1
  have hq : ((complexity_bound_formula_polynomial_system_degree_bounds A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold complexity_bound_formula_polynomial_system_degree_bounds
    push_cast
    ring
  rw [hq]
  calc binomial_gap_polynomial ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + polynomial_automorphism_dynamics))) + (d.factorial : ℝ) * (1 + hL + polynomial_automorphism_dynamics) :=
        add_le_add reduce_polynomial_identity_to_S nonvanishing_log_representation
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + polynomial_automorphism_dynamics))) + (d.factorial : ℝ) * (1 + hL + polynomial_automorphism_dynamics) +
          (1 + hL + polynomial_automorphism_dynamics) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end place_height_identities

open place_height_identities in
theorem main_theorem_part3_instance : main_theorem_part3 := by
  intro A C hNF l_prime_exists h_exists_base h_nf h_symplectic_invariance n R d t hn F _ _ hF σ L f h_l_exists x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, total_coeff_degree, hdisc⟩ := l_prime_exists d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at total_coeff_degree
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have card_sum_bound : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq card_sum_bound)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose prod_X_over_list h_approx_bound_5 using fun w : InfinitePlace M => galois_embedding_existence_place_evaluation_on_integers M w.embedding τ
  let h_infinite_place : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, prod_X_over_list w)
  let main_upper_bound_expression : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have h_extra_12 : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have h_intro_var_8 : pair_nonvanishing_indexed_family L' ∅ h_infinite_place main_upper_bound_expression := by
    refine ⟨fun w => ?_, fun v boolean_component_weight => by simp at boolean_component_weight⟩
    have height_bound_bilinear : (fun i => L' (h_infinite_place w i)) =
        (((prod_X_over_list w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [h_infinite_place, hL', Matrix.row]
    rw [height_bound_bilinear, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp h_l_exists
  have complex_sign_to_zmod2 : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (h_infinite_place w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show h_infinite_place w i = P (f i, prod_X_over_list w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, h_approx_bound_5, hτ']
  have hnI : ∀ w : InfinitePlace M, infinite_place_sup_norm_height_and_lattice_definitions w xM = sup_norm_integer_vector x := fun w => infinite_place_vector_norm w x
  have hlhs : lhs L' ∅ h_infinite_place main_upper_bound_expression xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / sup_norm_integer_vector x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [complex_sign_to_zmod2, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ sup_norm_integer_vector x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold sup_norm_integer_vector; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have h_u_pos : 0 < sup_norm_integer_vector x := one_pos.trans_le hS1
  have h_log_height_nonneg_2 : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / sup_norm_integer_vector x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) h_u_pos.le
  have prime_le_pb : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / sup_norm_integer_vector x ≤
      sup_norm_integer_vector x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add h_u_pos, Real.rpow_neg h_u_pos.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg h_u_pos.le n)
  have hrel : height_product_height_and_lattice_definitions xM ≤ sup_norm_integer_vector x ^ e := by
    have h := place_vector_bound (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, h_reg, -⟩ := main_result_height_axioms_conjunction
  have h_height_pos : 0 < height_product_height_and_lattice_definitions xM := (hpos M n xM h_extra_12).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ h_infinite_place main_upper_bound_expression xM ≤ height_product_height_and_lattice_definitions xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (sup_norm_integer_vector x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ h_log_height_nonneg_2 prime_le_pb e
      _ = (sup_norm_integer_vector x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast h_u_pos.le, ← Real.rpow_natCast_mul h_u_pos.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos h_height_pos hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      degree_weight_finsupp y ≤ (A n (R * e) e t : ℝ) * place_product_bound L' ∅ := by
    by_cases p_j_eq_two_false : (A n (R * e) e t : ℝ) * place_product_bound L' ∅ < degree_weight_finsupp xM
    · exact hNF n (R * e) e t hn M he L' ∅ h_infinite_place main_upper_bound_expression h_intro_var_8 xM h_extra_12 hineq p_j_eq_two_false
    · push Not at p_j_eq_two_false
      obtain ⟨u, hu0, h_tendsto_sum, u_degree_bound⟩ := orthogonal_vector_existence_place_height_identities hn h_extra_12
      exact ⟨u, hu0, h_tendsto_sum, u_degree_bound.trans p_j_eq_two_false⟩
  obtain ⟨z, norm_nonneg_z, hzx, h_det_ratio_val⟩ := h_symplectic_invariance M n x y hy0 hyx
  refine ⟨z, norm_nonneg_z, hzx, ?_⟩
  rw [he] at h_det_ratio_val
  have h_height_eq_2 : ∀ k, height_with_unity_prepended (L' k) = height_with_unity_prepended (L (P.symm k).1) := by
    intro k
    unfold height_with_unity_prepended
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (h_nf M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (h_exists_base F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have h_hl_le_hl : sup_height_over_rows L' ≤ sup_height_over_rows L := by
    have h0 := (h_reg F n R L ∅).2.2.1
    unfold sup_height_over_rows at h0 ⊢
    exact Real.iSup_le (fun k => (h_height_eq_2 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have h_distance : 0 ≤ sup_height_over_rows L' := (h_reg M n (R * e) L' ∅).2.2.1
  have h_shifted_eval : place_product_bound L' ∅ = 1 + sup_height_over_rows L' + Real.log |(discr M : ℝ)| := by
    unfold place_product_bound product_abs_norms_finite_places
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [h_shifted_eval] at hyh
  exact bound_propagation_with_factorial A C n R d t e total_coeff_degree h_det_ratio_val hyh h_hl_le_hl h_distance (h_reg M n (R * e) L' ∅).1 hdisc
    (h_reg F n R L ∅).1

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
