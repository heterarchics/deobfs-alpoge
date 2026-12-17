import Proofs.complex_field_embeddings
import Proofs.mv_poly_algebraic_dependence

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.algebraic_dependence_main_result

open MvPolynomial V.extended_scheme_height_properties complex_embedding_hensel_lift

theorem aeval_transfer_algebraic_dependence_main_result (hC : eval_ring_homomorphism_properties) {N : ℕ} {T : List ℕ} {Q : List signed_nat_list}
    (h_degree_le_n : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (hx : good_hypothesis T x) (hR : covers_indices_or_vanishes N T Q η)
    (hB : equiv_structure N η x) (g : MvPolynomial (Fin N) ℚ) (hg : aeval (fun i : Fin N => x i) g = 0) :
    aeval (fun i : Fin N => η i) g = 0 := by
  by_contra hw
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have halg : ∀ i < N, IsAlgebraic R₀ (η i) := by
    intro i hi
    by_cases h_mem_subring : i ∈ T
    · have h₁ : η i = η (T.get ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h_mem_subring⟩) := by
        rw [List.idxOf_get]
      have h₂ : η i ∈ R₀ := h₁ ▸ Algebra.subset_adjoin ⟨_, rfl⟩
      exact isAlgebraic_algebraMap (R := R₀) (A := ℂ) ⟨η i, h₂⟩
    · exact is_algebraic_from_relation hC T η _ _ ((hR i hi).resolve_left h_mem_subring)
  have hS : ∀ g : MvPolynomial (Fin N) ℚ,
      aeval (fun i : Fin N => η i) g ∈ Subalgebra.algebraicClosure R₀ ℂ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℚ R₀ ℂ]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p j hp =>
      simpa using mul_mem hp ((Subalgebra.mem_algebraicClosure R₀ ℂ).2 (halg j j.2))
  obtain ⟨q, zero_character_bounded_denominator, hq⟩ := ((Subalgebra.mem_algebraicClosure R₀ ℂ).1 (hS g)).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hw)
  have hsurj : ∀ c : R₀, ∃ h : MvPolynomial (Fin T.length) ℚ,
      aeval (fun l => η (T.get l)) h = c := by
    intro c
    have h₂ : (c : ℂ) ∈ (aeval fun l : Fin T.length => η (T.get l) :
        MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] ℂ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact c.2
    obtain ⟨h, hh⟩ := h₂
    exact ⟨h, hh⟩
  choose G hG using hsurj
  let ι : Fin T.length → Fin N := fun l => ⟨T.get l, h_degree_le_n _ (List.get_mem _ _)⟩
  let H : MvPolynomial (Fin N) ℚ :=
    ∑ j ∈ Finset.range (q.natDegree + 1), rename ι (G (q.coeff j)) * g ^ j
  have hG' : ∀ c, aeval ((fun i : Fin N => η i) ∘ ι) (G c) = c := hG
  have hH : aeval (fun i : Fin N => η i) H = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hq
    simp only [H, map_sum, map_mul, map_pow, aeval_rename, hG']
    simpa [Algebra.smul_def] using hq
  have hx₀ := algebraic_dependence_transfer_algebraic_dependence_main_result hB H hH
  simp only [H, map_sum, map_mul, map_pow, aeval_rename, hg] at hx₀
  simp only [Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
    mul_one] at hx₀
  have hG₀ : G (q.coeff 0) = 0 := (algebraicIndependent_iff.1 hx) _ hx₀
  apply zero_character_bounded_denominator
  have := hG (q.coeff 0)
  rw [hG₀, map_zero] at this
  exact Subtype.ext this.symm

theorem _root_.bounded_height_framework.computable_polynomial_axioms_and_schanuel.main_theorem_3 : algebraic_dependence_main_result := by
  intro hC N T Q h_degree_le_n
  classical
  refine ⟨?_, fun η x hx hR hB => ?_⟩
  · by_cases hex : ∃ h_complexity_nn, good_hypothesis T h_complexity_nn ∧ covers_indices_or_vanishes N T Q h_complexity_nn
    swap
    · exact ⟨∅, fun η hη hr => (hex ⟨η, hη, hr⟩).elim⟩
    obtain ⟨h_complexity_nn, h_nonneg_9, -⟩ := hex
    let t₀ : Fin T.length → ℂ := fun l => h_complexity_nn (T.get l)
    let u₀ : ℕ → ℂ := fun l => if h : l < T.length then t₀ ⟨l, h⟩ else 0
    let S : Fin N → Set ℂ := fun i => Set.range t₀ ∪ {a | alg_hom_smoothness (Q.getD i []) a u₀}
    have hS : ∀ i, (S i).Finite := fun i => (Set.finite_range t₀).union (finite_solution_set_algebraic_dependence_main_result hC _ _)
    let e : (Fin N → ℂ) → ℕ → ℂ := fun v i => if h : i < N then v ⟨i, h⟩ else 0
    have morphism_evaluation_at_points := (Set.Finite.pi (t := S) hS).image e
    refine ⟨morphism_evaluation_at_points.toFinset, fun η hη hr => ?_⟩
    have := mv_polynomial_countable_algebraic_dependence_main_result (ι := Fin T.length)
    obtain ⟨σ, hσ⟩ := ring_homs_same_kernel_agree_via_automorphism
      (aeval fun l : Fin T.length => η (T.get l) : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom
      (aeval t₀ : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom (by
        ext g
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        constructor <;> intro h
        · rw [(injective_iff_map_eq_zero _).1 hη g h, map_zero]
        · rw [(injective_iff_map_eq_zero _).1 h_nonneg_9 g h, map_zero])
    have threshold_3 : ∀ l, σ (η (T.get l)) = t₀ l := fun l => by simpa using hσ (X l)
    have approx_z_exists : ⇑σ ∘ indicator_fin2 T η = u₀ := by
      rw [list_lookup_commutes_with_map _ (map_zero σ)]
      funext l
      by_cases h : l < T.length
      · simp [indicator_fin2, u₀, h, ← threshold_3 ⟨l, h⟩]
      · simp [indicator_fin2, u₀, h]
    have he : ∀ i : Fin N, e (fun i => σ (η i)) i = σ (η i) := fun i => by simp [e]
    have hrel : ∀ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => e (fun i => σ (η i)) i) f = σ (aeval (fun i : Fin N => η i) f) := by
      intro f
      have h_sum_elim_eq : (fun i : Fin N => e (fun i => σ (η i)) i) = ⇑σ ∘ fun i : Fin N => η i := funext he
      rw [h_sum_elim_eq, algHom_commutes_aeval_complex_embedding_hensel_lift]
    refine ⟨e fun i => σ (η i), morphism_evaluation_at_points.mem_toFinset.2 ⟨fun i => σ (η i), fun i _ => ?_, rfl⟩,
      fun f hf => ?_, fun f hf => ?_⟩
    · by_cases h_mem_subring : (i : ℕ) ∈ T
      · refine Or.inl ⟨⟨T.idxOf (i : ℕ), List.idxOf_lt_length_iff.2 h_mem_subring⟩, ?_⟩
        rw [← threshold_3, List.idxOf_get]
      · refine Or.inr ?_
        obtain ⟨h₁, h₂⟩ := (hr i i.2).resolve_left h_mem_subring
        have key : ∀ p : signed_nat_list, p.val (cons_nat (σ (η i)) u₀) = σ (p.val (cons_nat (η i) (indicator_fin2 T η))) := by
          intro p
          rw [maps_to_val_eq hC (cons_nat (σ (η i)) u₀), maps_to_val_eq hC (cons_nat (η i) (indicator_fin2 T η)),
            algHom_commutes_aeval_complex_embedding_hensel_lift, prepend_map_commute, approx_z_exists]
        exact ⟨by rw [key, h₁, map_zero], by rw [key]; exact (map_ne_zero σ).2 h₂⟩
    · rw [hrel, hf, map_zero]
    · rw [hrel] at hf
      exact (map_eq_zero_iff σ σ.injective).1 hf
  · have existence_of_differentiable_determinant_function : RingHom.ker (aeval (fun i : Fin N => η i) : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom =
        RingHom.ker (aeval fun i : Fin N => x i : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom := by
      ext g
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ⟨algebraic_dependence_transfer_algebraic_dependence_main_result hB g, aeval_transfer_algebraic_dependence_main_result hC h_degree_le_n hx hR hB g⟩
    have := mv_polynomial_countable_algebraic_dependence_main_result (ι := Fin N)
    obtain ⟨σ, hσ⟩ := ring_homs_same_kernel_agree_via_automorphism _ _ existence_of_differentiable_determinant_function
    exact ⟨σ, fun i hi => by simpa using hσ (X ⟨i, hi⟩)⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.algebraic_dependence_main_result
