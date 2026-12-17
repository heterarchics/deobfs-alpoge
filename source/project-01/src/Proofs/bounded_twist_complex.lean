module
public import Proofs.flat_base_change_vanishing
public import Proofs.trivial_rank_one_data
public import Proofs.vanishing_ideal_degree_bound
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial hahn_series_homogeneous

namespace hahn_series_homogeneous.graded_complex

variable {ι B : Type} [CommRing B] (C : graded_complex ι B)

structure differential_complex_structure (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  twist_zero_eq_zero : ∀ k, C.twist 0 k = 0
  h_mv_poly_field : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def twist_bounded_by (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end hahn_series_homogeneous.graded_complex

namespace uniform_filtration_lift_structure

def shift_index_graded_kernel_cone (t r : ℕ) : ℕ := t + 1 - r

def bounded_twist_implication (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : graded_complex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.differential_complex_structure 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀) → C.twist_bounded_by (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      coeff_in_support_range (mult_by_variable_endomorphism 𝔞 (ν →₀ B')) (homogeneous_component_submodule_tensor 𝔞 (ν →₀ B')) q m

theorem shift_index_primrec : Primrec₂ shift_index_graded_kernel_cone :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem shift_index_computable : Computable₂ shift_index_graded_kernel_cone := shift_index_primrec.to_comp

theorem bounded_twist_implication.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : bounded_twist_implication n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : bounded_twist_implication n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex h_const_apply hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex h_const_apply hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : graded_complex ι B}

theorem twist_bounded_exists (C : graded_complex ι B) (r : ℕ) : ∃ t, C.twist_bounded_by r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem differential_surjectivity_implies_twist_bound {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.exactness_above_degree j d₀ :=
  fun _ _ v _ ratio_le_sum_cross => h v ratio_le_sum_cross

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem base_case_property_holds_graded_kernel_cone (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀)
    (h_const_apply : C.twist_bounded_by (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.decomposition_property_graded_complex_exactness 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact uniform_bound_property_graded_flatness_complex_3 ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (h_const_apply _ (Nat.sub_le _ _) l).trans_lt hm
  · exact card_lt_q_vanishing C n m hn

theorem flatness_of_module (hC : C.differential_complex_structure 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀)
    (h_const_apply : C.twist_bounded_by (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.adjusted_value m) :=
  flat_exact_sequence_implies_graded_flatness flat_exact_sequence_universe_polymorphic ι B C m
    (fun n _ => base_case_property_holds_graded_kernel_cone hex h_const_apply hm n)
    fun J left_kernel_of_one_minus_eps => main_result_graded_flatness_complex ι B C 𝔞 hC.twist_zero_eq_zero hC.h_mv_poly_field hloc J left_kernel_of_one_minus_eps m

theorem depth_bound_under_ring_map (hC : C.differential_complex_structure 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀)
    (h_const_apply : C.twist_bounded_by (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : shift_index_graded_kernel_cone t (Fintype.card ι) ≤ m) : descent_data_frobenius_lifting.quotient_degree_condition (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.map_graded_complex φ).exactness_above_degree j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    flat_base_change_vanishing_graded_flatness_complex_3 ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => flatness_of_module hC hex h_const_apply hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact complex_to_nakayama_step_graded_flatness_complex_3 ι R (C.map_graded_complex φ) (𝔞.map (map φ)) hC.rank_zero
    hC.twist_zero_eq_zero (differential_complex_base_change_universe_poly ι B R φ C 𝔞 hC.h_mv_poly_field) q m
    (base_case_property_holds_graded_kernel_cone hex' h_const_apply (by unfold shift_index_graded_kernel_cone at hm; omega) q)

end

theorem identity_is_witness : bounded_twist_implication shift_index_graded_kernel_cone := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex h_const_apply hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine nakayama_empty_index_main ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, shift_index_graded_kernel_cone] at hm
    omega
  exact nakayama_base_change ι B B' ν 𝔞 q m
    (depth_bound_under_ring_map hC hex h_const_apply hloc (algebraMap B B') q hm)

theorem successor_is_witness : bounded_twist_implication fun t _ => t + 1 :=
  identity_is_witness.mono fun _ _ => Nat.sub_le _ _

theorem polynomial_ring_initial_conditions (B : Type) [CommRing B] :
    (trivial_rank_one_data B).differential_complex_structure (Ideal.span {X 0}) ∧
      (trivial_rank_one_data B).twist_bounded_by 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end uniform_filtration_lift_structure

end bounded_height_framework_2.gaussian_theta_transformations
