import Proofs.diophantine_approximation_conditions
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_conditions_2
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

theorem common_field_for_sequences {ι K K' : Type} [Field K] [Field K'] (w : ι → K) (w' : ι → K') (h : algebraic_independence_bounding.equivalent_characters w w') :
    ∃ (K0 : Type) (_ : Field K0) (φ : K0 →+* K) (ψ : K0 →+* K') (g : ι → K0), φ ∘ g = w ∧ ψ ∘ g = w' := by
  let f : MvPolynomial ι ℤ →+* K := (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom
  let I := RingHom.ker f
  have hI : ∀ q ∈ I, (aeval w' : MvPolynomial ι ℤ →ₐ[ℤ] K').toRingHom q = 0 := fun q hq =>
    (h q).1 (RingHom.mem_ker.1 hq)
  let aeval_ring_hom_transcendence_composite_result : MvPolynomial ι ℤ ⧸ I →+* K := RingHom.kerLift f
  have h1 : Function.Injective aeval_ring_hom_transcendence_composite_result := RingHom.kerLift_injective f
  let j_cusp_form_discriminant_decay : MvPolynomial ι ℤ ⧸ I →+* K' := Ideal.Quotient.lift I _ hI
  have h2 : Function.Injective j_cusp_form_discriminant_decay := by
    refine (injective_iff_map_eq_zero j_cusp_form_discriminant_decay).2 fun a ha => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hq : aeval w' q = 0 := ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h q).2 hq))
  let _ : IsDomain (MvPolynomial ι ℤ ⧸ I) := h1.isDomain aeval_ring_hom_transcendence_composite_result
  refine ⟨FractionRing (MvPolynomial ι ℤ ⧸ I), inferInstance, IsFractionRing.lift h1, IsFractionRing.lift h2,
    fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i)), ?_, ?_⟩
  · funext i
    show IsFractionRing.lift h1 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w i
    rw [IsFractionRing.lift_algebraMap]
    exact (RingHom.kerLift_mk f (X i)).trans (aeval_X w i)
  · funext i
    show IsFractionRing.lift h2 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w' i
    rw [IsFractionRing.lift_algebraMap]
    exact (Ideal.Quotient.lift_mk I _ hI).trans (aeval_X w' i)

theorem ring_hom_preserves_interleave_val {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : signed_nat_list) :
    φ (p.val x) = p.val (φ ∘ x) := by
  unfold signed_nat_list.val
  rw [map_list_sum]
  simp [List.map_map, map_list_prod, Function.comp_def, apply_ite]

theorem scaled_sequence_commutes_with_map {R S : Type} (φ : R → S) (a : R) (x : ℕ → R) : φ ∘ cons_nat a x = cons_nat (φ a) (φ ∘ x) := by
  funext i
  cases i <;> rfl

theorem aeval_z_map_alpha_eq_val {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : ι → R) (q : MvPolynomial ι ℤ) :
    aeval (φ ∘ a) q = φ (aeval a q) := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left, Function.comp_def]
  congr 1
  exact RingHom.ext_int _ _

def corrected_point {k : Type} [Field k] (r n N : ℕ) (x γ : ℕ → k) (τ f : k) : Prop :=
  ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨ algebraic_independence_bounding.step_case N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * l + 1)

theorem iff_existential_condition {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (n N : ℕ) (γ : ℕ → k) (τ : k) :
    algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ corrected_point r n N x γ τ f := Iff.rfl

theorem field_hom_preserves_proj_condition (group_action_orbit_separation : algebraic_independence_bounding.integral_dependence_axioms) {k k' : Type} [Field k] [Field k'] (φ : k →+* k') (r n N : ℕ)
    (x γ : ℕ → k) (τ f : k) : corrected_point r n N (φ ∘ x) (φ ∘ γ) (φ τ) (φ f) ↔ corrected_point r n N x γ τ f := by
  have key : ∀ l i e : ℕ, ((φ ∘ x) (2 * l + 1) = 0 ∨ algebraic_independence_bounding.step_case N (φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e /
      (φ ∘ x) (2 * l + 1) ^ n) fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else
        algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) ↔ (x (2 * l + 1) = 0 ∨ algebraic_independence_bounding.step_case N
          (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u => if u % 2 = 0 then γ (u / 2) else
            algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * l + 1)) := by
    intro l i e
    have hy : φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e / (φ ∘ x) (2 * l + 1) ^ n =
        φ (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) := by simp [map_div₀]
    have hz : (fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) =
        φ ∘ fun u => if u % 2 = 0 then γ (u / 2) else algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * l + 1) := by
      funext u
      simp only [Function.comp_apply, algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps]
      split_ifs <;> simp [map_div₀]
    rw [hy, hz, group_action_orbit_separation.map, Function.comp_apply, map_eq_zero]
  unfold corrected_point
  simp only [key]

theorem diophantine_condition_monotone_in_N (group_action_orbit_separation : algebraic_independence_bounding.integral_dependence_axioms) {k : Type} [Field k] {r n N N' : ℕ} {x γ : ℕ → k} {τ : k} (h : N ≤ N')
    (hn : algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications r x n N γ τ) : algebraic_independence_bounding.diophantine_approximation_condition_transcendence_main_implications r x n N' γ τ := by
  obtain ⟨f, hf, hb⟩ := hn
  exact ⟨f, hf, fun l hl i hi e he => (hb l hl i hi e he).imp_right (group_action_orbit_separation.mono h)⟩

theorem proj_partial_sum_equivalence (E : List signed_nat_list) (r : ℕ) (x : ℕ → ℂ) : algebraic_independence_bounding.Proj E r (algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x) ↔ algebraic_independence_bounding.Proj E r x := by
  show (∃ y, _) ↔ ∃ y, _
  refine exists_congr fun y => ?_
  have e : (fun i => if i < 2 * r then algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps r x i else y i) = fun i => if i < 2 * r then x i else y i := by
    funext i
    unfold algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps
    split_ifs <;> rfl
  rw [e]

end bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_conditions_2
