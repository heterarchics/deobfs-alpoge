import Proofs.lattice_height_reduction

noncomputable section
namespace bounded_height_framework.number_field_height
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial diophantine_approximation_height_bounds Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data tangent_direction_condition conductor_sum)
variable {F : Type} [Field F]

private theorem integrality_degree_monotone_polynomial_homogenization_lift {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem size_monotone_inductive_step_arithmetic {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : system_data σ r} {g g' : ℕ}
    (h : 𝓛.size_bound_class g) (hg : g ≤ g') : 𝓛.size_bound_class g' :=
  ⟨h.1.trans hg, fun i => integrality_degree_monotone_polynomial_homogenization_lift (h.2.1 i) hg, fun i => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2 i) hg⟩

private theorem growth_lower_bound_schanuel_height_main {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem constant_nonneg_polynomial_substitution_lift_relations [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ conductor_sum c₀ := by
  unfold conductor_sum
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem subst_rename_totalDegree_le {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem power_bound_from_exponential {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem universal_power_conclusion_instance : prop_universal_with_power_hypothesis_conclusion := by
  intro lift_scale_factor a G hG hNF h_ideal_gen_prop h_intro_11 F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha h_size_param h_extra_17 hH cl_plus_aj_bound hη hQ
  have hle := growth_lower_bound_schanuel_height_main hG
  have house_pow_le_pow_house : (card σ + r + 1) ^ (card σ + 1) ≤ a := power_bound_from_exponential hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans house_pow_le_pow_house)
  have h_approx_bound_12 := constant_nonneg_polynomial_substitution_lift_relations c₀
  have e₀ : 1 ≤ height_bound_constant_def F := (lift_scale_factor F).1 ▸ ((lift_scale_factor F).2 1).1
  have e₁ : height_bound_constant_def F ≤ η := (lift_scale_factor F).1 ▸ (((lift_scale_factor F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have h_alg_indep_apply : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have field_descent_to_valuation : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A house_pow_le_pow_house (fun i => (hρ i).imp fun f hf => hf.1) h_size_param h_extra_17 with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨witness_and_props, c', A', hS', h_extra_12, hs', hh', h_one_le_rho⟩ :=
      h_intro_11 F σ r (G g) 𝓛 c₀ x V A _ hcard (size_monotone_inductive_step_arithmetic h_size_param (hle g)) h_extra_17 hR
    refine Or.inr ⟨witness_and_props, c', A', size_monotone_inductive_step_arithmetic hS' field_descent_to_valuation, h_extra_12, hs', h_one_le_rho, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have total_coeff_degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (subst_rename_totalDegree_le _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := h_ideal_gen_prop F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK total_coeff_degree hy hl ha (size_monotone_inductive_step_arithmetic h_size_param (hle g)) h_extra_17 hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum cl_plus_aj_bound
    obtain ⟨witness_and_props, c', A', hS', h_extra_12, hs', hh', h_one_le_rho⟩ :=
      h_intro_11 F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (size_monotone_inductive_step_arithmetic h_size_param ((hle g).trans (hle _))) h_extra_17 hR
    refine Or.inr ⟨witness_and_props, c', A', hS', h_extra_12, hs', h_one_le_rho, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end bounded_height_framework.number_field_height
