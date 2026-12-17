import Proofs.ideal_sheaf_pullback
import Proofs.subalgebra_saturation_lifting

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem spec_map_compatibility_open_immersion_and_ideal_sheaf_lifting {Y : presentation_data_descent_data_frobenius_lifting k K} (ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η)
    (prime_spec_base_iff : ∀ b c (q : PrimeSpectrum (Y.invert_coordinate b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.invert_coordinate c ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.invert_coordinate c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.invert_coordinate b ⊔ Y.invert_coordinate c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)).toRingHom Q).asIdeal := by
      intro hmem
      have tau_maps_into_o : Subalgebra.inclusion (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have house_one_le_one_house_function_and_theta_polynomials : Subalgebra.inclusion (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.invert_coordinate c ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c) hs⟩ :
            ↥(Y.invert_coordinate b ⊔ Y.invert_coordinate c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ tau_maps_into_o (isUnit_iff_exists_inv.mpr ⟨_, house_one_le_one_house_function_and_theta_polynomials⟩))
    obtain ⟨q', hq'⟩ := (prime_spec_base_iff b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, q_exists⟩ := eq_of_same_error_bound (A := Y.invert_coordinate c) (B := Y.invert_coordinate b ⊔ Y.invert_coordinate c) (ι c) η (hη c)
    _ hh hr
  exact q_exists

theorem ideal_sheaf_section_transfer {Y : presentation_data_descent_data_frobenius_lifting k K} (ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η)
    (prime_spec_base_iff : ∀ b c (q : PrimeSpectrum (Y.invert_coordinate b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.invert_coordinate b) (ha : a ∈ ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b)) :
    ∃ (e : ℕ) (a' : Y.invert_coordinate c), a' ∈ ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J φ) (spec_map_compatibility_open_immersion_and_ideal_sheaf_lifting ι hopen η hη prime_spec_base_iff b c)
  simp only [ideal_sheaf_pullback_naturality] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.invert_coordinate b ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c) a ∈
      (ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.invert_coordinate c ≤ Y.invert_coordinate b ⊔ Y.invert_coordinate c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.invert_coordinate c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.invert_coordinate b ⊔ Y.invert_coordinate c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.invert_coordinate c) : K) ^ n * y ∈ Y.invert_coordinate c := by
    intro y hy
    rw [sup_comm] at hy
    exact ratio_saturation_condition Y c b y hy
  obtain ⟨n, a', ha', he⟩ := ideal_membership_saturation le_sup_right ⟨_, hs⟩ hB
    (ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
