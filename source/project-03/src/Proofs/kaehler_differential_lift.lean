module
public import Proofs.kahler_differential_basis

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem field_preserves_membership (P : structure_data_graded_localization_algebra B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ normalized_weyl_element B y) : P.field E i f ∈ normalized_weyl_element B y := by
  unfold normalized_weyl_element at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact localized_subalgebra_le_ratio B y c (P.field_preserves_local_ring hy E i (ratio_in_valuation_ring_graded_localization_algebra y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def derivation_from_P (P : structure_data_graded_localization_algebra B ν g y) : Derivation B (normalized_weyl_element B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem derivation_from_P_apply (P : structure_data_graded_localization_algebra B ν g y) (t : normalized_weyl_element B y) :
    derivation_from_P P t = fun j => P.deriv j t :=
  rfl

private abbrev kaehler_lift_from_P (P : structure_data_graded_localization_algebra B ν g y) : Ω[normalized_weyl_element B y⁄B] →ₗ[normalized_weyl_element B y] Fin g → K :=
  (derivation_from_P P).liftKaehlerDifferential

private theorem kaehler_lift_apply_D (P : structure_data_graded_localization_algebra B ν g y) (t : normalized_weyl_element B y) :
    kaehler_lift_from_P P (KaehlerDifferential.D B (normalized_weyl_element B y) t) = fun j => P.deriv j t :=
  (derivation_from_P P).liftKaehlerDifferential_comp_D t

private theorem kaehler_lift_injective (P : structure_data_graded_localization_algebra B ν g y) (hP : kaehler_differential_vanishing P) :
    Function.Injective (kaehler_lift_from_P P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (normalized_weyl_element B y) (Set.range (KaehlerDifferential.D B (normalized_weyl_element B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, kaehler_lift_apply_D, derivation_from_P_apply, Subalgebra.smul_def] using h


private theorem span_range_derivatives_surjective (P : structure_data_graded_localization_algebra B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (adjoin_subalgebra B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → normalized_weyl_element B y),
      (∀ i, (u i : K) ∈ adjoin_subalgebra B y c ∧ (v i : K) ∈ adjoin_subalgebra B y c) ∧
        kaehler_lift_from_P P (∑ i, u i • KaehlerDifferential.D B (normalized_weyl_element B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, localized_subalgebra_le_ratio B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, ratio_in_subalgebra B y (a i) c⟩,
    fun i => ⟨(f i).2, ratio_in_valuation_ring_graded_localization_algebra y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, derivation_from_P_apply, Subalgebra.smul_def, ← ha]

private theorem field_cofactor_expansion (P : structure_data_graded_localization_algebra B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.grading_map (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.minor_scalar_vector_decomposition E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [structure_data_graded_localization_algebra.field]

private theorem minor_update_vanishing (P : structure_data_graded_localization_algebra B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.minor_determinant_eq]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem cofactor_minor_identity (P : structure_data_graded_localization_algebra B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.coefficient_def E k j * ∑ i, c i * P.grading_map (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.cofactor_minor_expansion,
    minor_update_vanishing]
  simp

private theorem unit_inverse_product_one_valuation_ring_division_transfer {u : B} (hu : IsUnit u) (i : Fin g) :
    first_entry_indicator u i * first_entry_indicator (↑hu.unit⁻¹ : B) i = 1 := by
  unfold first_entry_indicator
  split_ifs <;> simp

theorem kahler_differentials_basis_conclusion : basis_of_kahler_differentials_from_minor := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := kaehler_lift_injective P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, kaehler_lift_from_P P ω = P.grading_map e := fun e =>
    have ⟨_, _, _, _, h⟩ := span_range_derivatives_surjective P (P.deriv_ratio_in_span hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set membership_implies_cauchy : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => first_entry_indicator (P.minor E) i * membership_implies_cauchy
  let b_indicator : Fin g → B := fun i => first_entry_indicator membership_implies_cauchy i
  let e : Fin g → Ω[normalized_weyl_element B y⁄B] := fun i => s i • ω (E i)
  have h_phi_prop : ∀ i, kaehler_lift_from_P P (e i) = s i • P.grading_map (E i) := fun i => by
    simp [e, hω]
  have theta_series_eq : ∀ i, b_indicator i * s i = membership_implies_cauchy := fun i => by
    linear_combination membership_implies_cauchy * unit_inverse_product_one_valuation_ring_division_transfer hu i
  have transcendence_basis_implies_intermediate_field_generation : ∀ i, s i * (P.minor E * b_indicator i) = 1 := fun i => by
    linear_combination first_entry_indicator (P.minor E) i * b_indicator i * hu.val_inv_mul +
      unit_inverse_product_one_valuation_ring_division_transfer hu i
  let coeff : normalized_weyl_element B y → Fin g → normalized_weyl_element B y := fun v i =>
    ⟨b_indicator i • P.field E i v, Subalgebra.smul_mem _ (field_preserves_membership P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (b_indicator i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (normalized_weyl_element B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [kaehler_lift_apply_D]
    ext j
    simp only [map_sum, LinearMap.map_smul, h_phi_prop, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A membership_implies_cauchy * (P.field E i v * P.grading_map (E i) j) := by
          rw [← Finset.mul_sum, field_cofactor_expansion, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← theta_series_eq i, map_mul]
          ring
  have hli : LinearIndependent (normalized_weyl_element B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.coefficient_def E k j * kaehler_lift_from_P P ω j) hc
    simp only [map_sum, LinearMap.map_smul, h_phi_prop, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := cofactor_minor_identity P E k fun i => algebraMap (normalized_weyl_element B y) K (c i) * A (s i)
    have h2 : algebraMap (normalized_weyl_element B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (b_indicator k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, transcendence_basis_implies_intermediate_field_generation, map_one, mul_one] at h'
    exact Subtype.ext h'
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span (normalized_weyl_element B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli homogeneous_submodule_as_span, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (normalized_weyl_element B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli homogeneous_submodule_as_span i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, unit_inverse_product_one_valuation_ring_division_transfer,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, complex_sign_to_zmod2⟩ :=
      span_range_derivatives_surjective P (Submodule.smul_of_tower_mem _ (s a) (P.deriv_ratio_in_span hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [h_phi_prop, complex_sign_to_zmod2])

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
