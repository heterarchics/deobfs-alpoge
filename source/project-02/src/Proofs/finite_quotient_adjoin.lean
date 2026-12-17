import Proofs.base_change_admissible

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data

private lemma finite_quotient_of_adjoin_top {K R : Type} [Field K] [CommRing R] [Algebra K R] (y : R)
    (hy : Algebra.adjoin K {y} = ⊤) (J : Ideal R) (p : Polynomial K) (hp : p ≠ 0)
    (h_hp_exists : Polynomial.aeval y p ∈ J) : Module.Finite K (R ⧸ J) := by
  set z := Ideal.Quotient.mkₐ K J y
  have hz : IsIntegral K z := by
    refine (IsAlgebraic.isIntegral ⟨p, hp, ?_⟩)
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h_hp_exists
  have htop : Algebra.adjoin K {z} = ⊤ := by
    rw [show ({z} : Set (R ⧸ J)) = Ideal.Quotient.mkₐ K J '' {y} by simp [z], Algebra.adjoin_image, hy,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K J
  have : Module.Finite K (Algebra.adjoin K {z}) := hz.fg_adjoin_singleton |> Module.Finite.iff_fg.mpr
  rw [htop] at this
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := K) (A := R ⧸ J)).toLinearEquiv

private lemma finite_quotient_of_adjoin_finite {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (y : A) [Module.Finite (Algebra.adjoin K {y}) A] (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite K (A ⧸ I) := by
  set S := Algebra.adjoin K {y}
  set J : Ideal S := I.comap (algebraMap S A)
  have left_kernel_of_one_minus_eps : J ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxI (Algebra.IsIntegral.isIntegral x)
  obtain ⟨c, h_extra_19, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot left_kernel_of_one_minus_eps
  have h_smul_eq_2 : (c : A) ∈ Set.range (Polynomial.aeval (R := K) y) := by
    rw [← AlgHom.coe_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.2
  obtain ⟨p, hp⟩ := h_smul_eq_2
  set y' : S := ⟨y, Algebra.self_mem_adjoin_singleton K y⟩
  have hpc : Polynomial.aeval y' p = c := by
    apply Subtype.val_injective
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply S.val y' p).symm
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hpc, map_zero])
  have hy' : Algebra.adjoin K {y'} = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Module.Finite K (S ⧸ J) := finite_quotient_of_adjoin_top y' hy' J p hp0 (hpc ▸ h_extra_19)
  have : I.LiesOver J := ⟨rfl⟩
  exact Module.Finite.trans (S ⧸ J) (A ⧸ I)

theorem quotient_finite_dim_over_base : pair_step_bound_implies_quotient_finite := by
  intro cells F _ g A I hA hI
  obtain ⟨-, add_order_eq_n, sieve_nonzero_cond⟩ := hA
  have h_flatness := cells.height_with_iff.h_order_valuation F g A
  obtain ⟨C, hC, -, mv_poly_bounded⟩ := h_flatness.1 add_order_eq_n sieve_nonzero_cond
  have h_nat_degree_bound_3 : integral_covering_and_lifting.leading_term_at_k (2 * g + 1) (C.f (2 * g + 1)) :=
    (cells.height_with_iff.ring_span_char F g C hC).2.1 _ (by omega)
  have hmem : C.f (2 * g + 1) ∈ A := mv_poly_bounded ▸ Algebra.subset_adjoin ⟨_, rfl⟩
  obtain ⟨hfin, -⟩ := (h_flatness.2 C hC mv_poly_bounded).2.2 (2 * g + 1) ⟨_, hmem⟩ h_nat_degree_bound_3 (by omega)
  exact finite_quotient_of_adjoin_finite (⟨_, hmem⟩ : A) I hI

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
