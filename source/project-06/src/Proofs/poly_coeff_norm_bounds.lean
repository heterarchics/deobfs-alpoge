module
public import Proofs.schinzel_height_property

public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)

variable {γ : Type} [Fintype γ] {s : ℕ}

private def sum_nat_abs_coeffs_schanuel_height_main {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_nat_abs_coeffs_extend_support {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    sum_nat_abs_coeffs_schanuel_height_main P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem sum_nat_abs_coeffs_add_le_schanuel_height_main {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_schanuel_height_main (P + Q) ≤ sum_nat_abs_coeffs_schanuel_height_main P + sum_nat_abs_coeffs_schanuel_height_main Q := by
  classical
  rw [sum_nat_abs_coeffs_extend_support (P + Q) support_add, sum_nat_abs_coeffs_extend_support P Finset.subset_union_left,
    sum_nat_abs_coeffs_extend_support Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_nat_abs_coeffs_finset_sum_le_schanuel_height_main {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_schanuel_height_main (∑ i ∈ S, P i) ≤ ∑ i ∈ S, sum_nat_abs_coeffs_schanuel_height_main (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_schanuel_height_main]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeffs_add_le_schanuel_height_main _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_nat_abs_coeffs_monomial_le {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : sum_nat_abs_coeffs_schanuel_height_main (monomial n a) ≤ a.natAbs := by
  classical
  rw [sum_nat_abs_coeffs_extend_support _ support_monomial_subset]
  simp

private def fst_component_finsupp (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def snd_component_finsupp (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem fst_component_total_degree_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((fst_component_finsupp m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [fst_component_finsupp]

private theorem snd_component_total_degree_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((snd_component_finsupp m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [snd_component_finsupp]

private def eval_poly_ring_hom (c : γ → ℚ) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) ℚ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem evaluation_via_sum_elim_equals_aeval {A : Type} [CommRing A] [Algebra ℚ A] (c : γ → ℚ) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : ring_hom_from_pq (algebraMap ℚ A ∘ c) x p = aeval x (eval_poly_ring_hom c p) := by
  have h : ring_hom_from_pq (algebraMap ℚ A ∘ c) x = (aeval x).toRingHom.comp (eval_poly_ring_hom c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ring_hom_from_pq, eval_poly_ring_hom]
    · rintro (k | i) <;> simp [ring_hom_from_pq, eval_poly_ring_hom]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem eval_coeff_eval_commute (c : γ → ℚ) (t : Fin s → ℚ) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ring_hom_from_pq c t p = eval t (eval_poly_ring_hom c p) := by
  simpa [coe_aeval_eq_eval] using evaluation_via_sum_elim_equals_aeval c t p

private theorem map_monomial_decomposition (c : γ → ℚ) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    eval_poly_ring_hom c (monomial m a) = monomial (snd_component_finsupp m) (aeval c (monomial (fst_component_finsupp m) a)) := by
  rw [eval_poly_ring_hom, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [fst_component_finsupp, snd_component_finsupp, map_prod, map_pow, mul_assoc]

private theorem eval_coeff_sum_expansion (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_poly_ring_hom c q = ∑ m ∈ q.support, monomial (snd_component_finsupp m) (aeval c (monomial (fst_component_finsupp m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [map_monomial_decomposition]

open Classical in
private def extract_homogeneous_component (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if snd_component_finsupp m = α then monomial (fst_component_finsupp m) (q.coeff m) else 0

private theorem eval_coeff_coefficient_formula (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (eval_poly_ring_hom c q).coeff α = aeval c (extract_homogeneous_component q α) := by
  classical
  rw [eval_coeff_sum_expansion, extract_homogeneous_component, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem total_degree_nonincrease (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval_poly_ring_hom c q).totalDegree ≤ q.totalDegree := by
  rw [eval_coeff_sum_expansion]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((snd_component_total_degree_le m).trans (le_totalDegree hm))

private theorem component_preserves_degree_bound {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : main_estimates_and_descent e q) (α : Fin s →₀ ℕ) :
    main_estimates_and_descent e (extract_homogeneous_component q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((fst_component_total_degree_le m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (sum_nat_abs_coeffs_finset_sum_le_schanuel_height_main _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact sum_nat_abs_coeffs_monomial_le _ _
    · simp [sum_nat_abs_coeffs_schanuel_height_main]

omit [Fintype γ] in
private theorem poly_eval_vanishes_from_coeffs {c : γ → ℚ} {t : Fin s → ℚ} (ϑ : ℚ)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, ring_hom_from_pq c t (p.coeff k) = 0) : poly_eval_via_split_hom c t ϑ p = 0 := by
  simp [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem eval_vanishes_transfer {K : Type} [Field K] [CharZero K] {c : γ → ℚ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (t : Fin s → ℚ) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : ring_hom_from_pq (algebraMap ℚ K ∘ c) T p = 0) : ring_hom_from_pq c t p = 0 := by
  rw [evaluation_via_sum_elim_equals_aeval] at hp
  rw [eval_coeff_eval_commute, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem growth_lower_bound_schanuel_height_main {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem main_hypothesis_with_iterated_bound_holds : main_hypothesis_with_iterated_bound := by
  intro a G hG hinv hquot γ _ s g W f c H K _ _ T Θ t ϑ hγ h_int_structure hW hf hH hc hT h_root_exist exists_orthogonal_nilpotent_element h_nilpotent_5 eval_nonzero_2
  obtain ⟨q, b', hq, -, zero_character_bounded_denominator, hqb⟩ := hinv g K γ (Fin s) (algebraMap ℚ K ∘ c) T Θ W f h_int_structure hW hf h_root_exist exists_orthogonal_nilpotent_element h_nilpotent_5
  by_cases h_poly_eval_zero_7 : poly_eval_via_split_hom c t ϑ f = 0
  swap
  · exact Or.inr h_poly_eval_zero_7
  left
  set R := Polynomial.C q - b' * f with hR
  have infimum_related_value := Polynomial.modByMonic_add_div R W
  have h_poly_eval_zero_4 : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ R = 0 := by
    simp only [poly_eval_via_split_hom, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have poly_eval_zero : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← infimum_related_value] at h_poly_eval_zero_4
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_poly_eval_zero_4 h_root_exist ⊢
    rwa [h_root_exist, zero_mul, add_zero] at h_poly_eval_zero_4
  have h_deg := exists_orthogonal_nilpotent_element (R %ₘ W) (Polynomial.degree_modByMonic_lt R h_int_structure) poly_eval_zero
  have h_eval_zero_6 : poly_eval_via_split_hom c t ϑ (R %ₘ W) = 0 :=
    poly_eval_vanishes_from_coeffs ϑ fun k => eval_vanishes_transfer hT t (h_deg k)
  have hqt : ring_hom_from_pq c t q = 0 := by
    have h_poly_eval_zero_3 : poly_eval_via_split_hom c t ϑ R = 0 := by
      rw [← infimum_related_value]
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_eval_zero_6 eval_nonzero_2 ⊢
      rw [h_eval_zero_6, eval_nonzero_2, zero_mul, add_zero]
    simp only [poly_eval_via_split_hom, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at h_poly_eval_zero_3 h_poly_eval_zero_7
    rwa [h_poly_eval_zero_7, mul_zero, sub_zero] at h_poly_eval_zero_3
  have homogeneous_component_id : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (growth_lower_bound_schanuel_height_main hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((homogeneous_component_id g).trans (homogeneous_component_id (G g))) 1)) (growth_lower_bound_schanuel_height_main hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_b_le_c_n : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨eval_poly_ring_hom c q, fun h0 => zero_character_bounded_denominator ?_, ?_, fun α => ?_, ?_⟩
  · rw [evaluation_via_sum_elim_equals_aeval, h0, map_zero]
  · exact (total_degree_nonincrease c q).trans (hq.1.trans ((homogeneous_component_id _).trans (homogeneous_component_id _)))
  · have hQ : bounded_rational_expression (G g) c (aeval c (extract_homogeneous_component q α)) :=
      ⟨extract_homogeneous_component q α, 1, component_preserves_degree_bound hq α, by simp [main_estimates_and_descent, Nat.one_le_two_pow], by simp, by simp⟩
    rw [eval_coeff_coefficient_formula]
    refine (hquot (G g) ℚ γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right h_b_le_c_n (by linarith)
  · rw [← eval_coeff_eval_commute]
    exact hqt

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
