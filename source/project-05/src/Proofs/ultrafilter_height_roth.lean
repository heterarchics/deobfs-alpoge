module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField diophantine_approximation_height_bounds Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def bounded_by_weight_along_ultrafilter (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def bounded_subring_ultrafilter_height_main_assembly (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : good_curve_structure) (left_kernel_of_one_minus_eps : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | bounded_by_weight_along_ultrafilter U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i h_coeff_bound_9 d_is_integral
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, left_kernel_of_one_minus_eps] with i h_coeff_bound_9 d_is_integral hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i h_coeff_bound_9
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using h_coeff_bound_9

private def eventually_zero_ideal (hL : good_curve_structure) (left_kernel_of_one_minus_eps : ∀ᶠ i in U, 1 ≤ J i) : Ideal (bounded_subring_ultrafilter_height_main_assembly U J F hL left_kernel_of_one_minus_eps) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai main_hypothesis_chain_two_unconditional
    simp [hai, main_hypothesis_chain_two_unconditional]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma mem_eventually_zero_ideal_iff {hL : good_curve_structure} {left_kernel_of_one_minus_eps : ∀ᶠ i in U, 1 ≤ J i} (a : bounded_subring_ultrafilter_height_main_assembly U J F hL left_kernel_of_one_minus_eps) :
    a ∈ eventually_zero_ideal (F := F) hL left_kernel_of_one_minus_eps ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma bounded_subring_mod_zero_is_field (hL : good_curve_structure) (left_kernel_of_one_minus_eps : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (bounded_subring_ultrafilter_height_main_assembly U J F hL left_kernel_of_one_minus_eps ⧸ eventually_zero_ideal (F := F) hL left_kernel_of_one_minus_eps) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((mem_eventually_zero_ideal_iff _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_eventually_zero_ideal_iff a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : bounded_by_weight_along_ultrafilter U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i h_coeff_bound_9
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact h_coeff_bound_9
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_eventually_zero_ideal_iff]
    filter_upwards [hna] with i hi
    simp [hi]

private def quotient_rep_component (hL : good_curve_structure) (left_kernel_of_one_minus_eps : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : bounded_subring_ultrafilter_height_main_assembly U J F hL left_kernel_of_one_minus_eps ⧸ eventually_zero_ideal (F := F) hL left_kernel_of_one_minus_eps) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma quotient_rep_agrees_eventually (hL : good_curve_structure) (left_kernel_of_one_minus_eps : ∀ᶠ i in U, 1 ≤ J i) (a : bounded_subring_ultrafilter_height_main_assembly U J F hL left_kernel_of_one_minus_eps) :
    ∀ᶠ i in U, quotient_rep_component hL left_kernel_of_one_minus_eps i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (eventually_zero_ideal (F := F) hL left_kernel_of_one_minus_eps) a)).choose_spec
  rw [Ideal.Quotient.eq, mem_eventually_zero_ideal_iff] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [quotient_rep_component] using hi)

theorem main_result_height_implies_roth : height_implies_Roth := by
  intro hL U J F _ _ left_kernel_of_one_minus_eps
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := left_kernel_of_one_minus_eps.eventually_ge_atTop 1
  have hmax : (eventually_zero_ideal (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (bounded_subring_mod_zero_is_field hL h1)
  letI : Field (bounded_subring_ultrafilter_height_main_assembly U J F hL h1 ⧸ eventually_zero_ideal (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (bounded_subring_ultrafilter_height_main_assembly U J F hL h1 ⧸ eventually_zero_ideal (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (eventually_zero_ideal (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, mem_eventually_zero_ideal_iff] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨ultrafilter_limit_field_structure.mk (bounded_subring_ultrafilter_height_main_assembly U J F hL h1 ⧸ eventually_zero_ideal (F := F) hL h1) (quotient_rep_component hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := quotient_rep_agrees_eventually (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := quotient_rep_agrees_eventually (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, quotient_rep_agrees_eventually (F := F) hL h1 a, quotient_rep_agrees_eventually (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := quotient_rep_agrees_eventually (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, quotient_rep_agrees_eventually (F := F) hL h1 a, quotient_rep_agrees_eventually (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact quotient_rep_agrees_eventually (F := F) hL h1 ⟨a, C, ha⟩

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
