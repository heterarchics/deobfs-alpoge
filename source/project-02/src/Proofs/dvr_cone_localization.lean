import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure bounded_height_framework.V.extended_scheme_height_properties
open main_multivariable_approximation (valuation_dominance_condition_main_multivariable_approximation)

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem approx_scaling_invariance {κ : Type} {g : κ → K} {f : K} (h : valuation_dominance_condition_main_multivariable_approximation k g f) (c : K) :
    valuation_dominance_condition_main_multivariable_approximation k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem approx_span_membership {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (frame_derivative_formula : ∀ i, valuation_dominance_condition_main_multivariable_approximation k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : valuation_dominance_condition_main_multivariable_approximation k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := frame_derivative_formula i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem append_span_irrelevance {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    delta_implies_algebraic_independence k (Fin.append ζ w) t = delta_implies_algebraic_independence k w t := by
  unfold delta_implies_algebraic_independence
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

private theorem subalgebra_le_adjoin (A : Subalgebra k K) (s : K) : A ≤ adjoin_inverse_eval A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem cone_contains_inverse (A : Subalgebra k K) (s : K) : s⁻¹ ∈ adjoin_inverse_eval A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem cone_mono_mul {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (height_of_finite_family_nonneg : t ≠ 0) :
    adjoin_inverse_eval A s ≤ adjoin_inverse_eval A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ height_of_finite_family_nonneg, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (subalgebra_le_adjoin A _ ht) (cone_contains_inverse A _)
  · exact subalgebra_le_adjoin A _ hx

private theorem cone_iterated_eq_mul {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (height_of_finite_family_nonneg : t ≠ 0) : adjoin_inverse_eval (adjoin_inverse_eval A s) t = adjoin_inverse_eval A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact cone_mono_mul hs hs0 (cone_contains_inverse A t)
    · exact cone_mono_mul ht height_of_finite_family_nonneg hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (subalgebra_le_adjoin _ _ (cone_contains_inverse A s)) (cone_contains_inverse _ t)
    · exact subalgebra_le_adjoin _ _ (subalgebra_le_adjoin A s hx)

private theorem nonideal_element_nonzero {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem cone_finite_intersection_nonempty {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ subalgebra_localization_denominators A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ adjoin_inverse_eval A t := by
  classical
  choose s hs approximation_bound_transfer using hf
  have H_product_rule : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, H_product_rule, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (approximation_bound_transfer i)
  have kernel_nonzero := nonideal_element_nonzero q H_product_rule
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (subalgebra_le_adjoin A _ hA) (cone_contains_inverse A _)

private theorem cone_data_cone_fundamental_theory.cone_membership_condition_cone_fundamental_theory.mono {P : cone_data_cone_fundamental_theory K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.cone_membership_condition_cone_fundamental_theory S z a l) :
    P.cone_membership_condition_cone_fundamental_theory T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem cone_data_cone_fundamental_theory.cone_membership_condition_cone_fundamental_theory.cone_avoid_prime_ideal {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : cone_data_cone_fundamental_theory K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.cone_membership_condition_cone_fundamental_theory (subalgebra_localization_denominators A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.cone_membership_condition_cone_fundamental_theory (adjoin_inverse_eval A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, frame_derivative_formula, h_mem_set_6⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ subalgebra_localization_denominators A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := cone_finite_intersection_nonempty q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact h_mem_set_6
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases frame_derivative_formula with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem cone_main_result_cone_fundamental_theory_8 : cone_decomposition_from_smooth_existence := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, h_local_bound_9⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, m_n_property, hch⟩ := h.disc_height_prop k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      good_parametrization_structure (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.cone_membership_condition_cone_fundamental_theory R z a l) fun b q hq => by
      obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, hlocal⟩ := h_local_bound_9 b
      obtain ⟨z, a, l, hz, h_good_regime⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.lift_to_QD k K n (0 + 2) ![0, 1] (Y.local_deriv_bound b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := h_good_regime.cone_avoid_prime_ideal q
      have hu0 := nonideal_element_nonzero q hu
      have height_of_finite_family_nonneg := nonideal_element_nonzero q ht
      have hut : ((u * t : Y.local_deriv_bound b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.local_deriv_bound b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 height_of_finite_family_nonneg)).2.1 aeval_homogeneous_scaling_span_integrality_transcendence
      · rw [hut, ← cone_iterated_eq_mul u.2 t.2 hu0 height_of_finite_family_nonneg]
        exact (h.away k K (adjoin_inverse_eval (Y.local_deriv_bound b) u) t (subalgebra_le_adjoin _ _ t.2) height_of_finite_family_nonneg).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => cone_mono_mul u.2 hu0 hx
  obtain ⟨ζ, h_trans_degree_2, zeta_nonneg, h_degree_7, trans_degree_result⟩ := h.exact_transcendence_degree_integrality k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.shift_deriv k K n).1 _ h_degree_7
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := m_n_property 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_zeta_3 : ∀ i, valuation_dominance_condition_main_multivariable_approximation k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using trans_degree_result j
  have theta_series_eq : ∀ i, valuation_dominance_condition_main_multivariable_approximation k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine approx_span_membership m_n_property ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h_trans_degree_2 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, delta_implies_algebraic_independence k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = delta_implies_algebraic_independence k w (w (s b)) := by
    intro b
    rw [← append_span_irrelevance w ζ h_trans_degree_2 (w (s b))]
    unfold delta_implies_algebraic_independence
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ zeta_nonneg]
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
    D := D
    one := by simp only [Fin.append_left]; exact div_self zeta_nonneg
    basis := by simpa only [Fin.append_left] using h_degree_7
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) zeta_nonneg
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ zeta_nonneg, div_one] at h3
    dom := fun i => ⟨by
        convert approx_scaling_invariance (h_zeta_3 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert approx_scaling_invariance (theta_series_eq i) (ζ 0) using 1
        funext j
        simp⟩
    local_deriv_bound := fun b => by
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.cone_membership_condition_cone_fundamental_theory (delta_implies_algebraic_independence k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end bounded_height_framework.height_bound_conjectures_2.Cone
