import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.galois_unit_group_bounds
import Proofs.permutation_action_invariants
import Proofs.unit_negative_log_place
import Proofs.zero_sum_matrix_kernel

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace lifting_hypotheses

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem galois_unit_coeq (σ : Gal(M/K)) (x : Mˣ) :
    ((galois_unit_homomorphism K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def orbit_representative_infinite_place (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem exists_gal_elem_fixing_restriction (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • orbit_representative_infinite_place (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [orbit_representative_infinite_place, ← hg, inv_smul_smul]

private theorem restriction_independent_of_gal (σ : Gal(M/K)) (w : InfinitePlace M) :
    orbit_representative_infinite_place (K := K) (σ • w) = orbit_representative_infinite_place (K := K) w := by
  unfold orbit_representative_infinite_place
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def choose_gal_lift (w : InfinitePlace M) : Gal(M/K) :=
  (exists_gal_elem_fixing_restriction (K := K) w).choose

private theorem chosen_gal_lift_restriction (w : InfinitePlace M) : choose_gal_lift (K := K) w • orbit_representative_infinite_place (K := K) w = w :=
  (exists_gal_elem_fixing_restriction (K := K) w).choose_spec

private noncomputable def choose_unit_small_at_other_places (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (unit_negative_log_at_infinite_place (K := K) v).choose

private theorem unit_log_negative_at_other_places (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((choose_unit_small_at_other_places (K := K) v : Mˣ) : M)) < 0 :=
  (unit_negative_log_at_infinite_place (K := K) v).choose_spec.1 w h

private theorem unit_fixed_by_stabilizer (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((choose_unit_small_at_other_places (K := K) v : Mˣ) : M) = (choose_unit_small_at_other_places (K := K) v : Mˣ) :=
  (unit_negative_log_at_infinite_place (K := K) v).choose_spec.2 g h

private noncomputable def unit_sum_mod_p (w : InfinitePlace M) : Mˣ :=
  galois_unit_homomorphism K M (choose_gal_lift (K := K) w) (choose_unit_small_at_other_places (K := K) (orbit_representative_infinite_place (K := K) w))

private theorem archimedean_unit_in_target (w : InfinitePlace M) : unit_sum_mod_p (K := K) w ∈ image_of_oeM_units M :=
  galAction_preserves_integral_units _ _ ⟨_, rfl⟩

private theorem archimedean_unit_galois_formula (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • orbit_representative_infinite_place (K := K) w = w) :
    unit_sum_mod_p (K := K) w = galois_unit_homomorphism K M g (choose_unit_small_at_other_places (K := K) (orbit_representative_infinite_place (K := K) w)) := by
  apply Units.ext
  rw [unit_sum_mod_p, galois_unit_coeq, galois_unit_coeq]
  have hfix : (g⁻¹ * choose_gal_lift (K := K) w) • orbit_representative_infinite_place (K := K) w = orbit_representative_infinite_place (K := K) w := by
    rw [mul_smul, chosen_gal_lift_restriction, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (unit_fixed_by_stabilizer (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem archimedean_unit_galois_equivariance (σ : Gal(M/K)) (w : InfinitePlace M) :
    galois_unit_homomorphism K M σ (unit_sum_mod_p (K := K) w) = unit_sum_mod_p (K := K) (σ • w) := by
  rw [archimedean_unit_galois_formula (σ • w) (σ * choose_gal_lift (K := K) w) (by rw [restriction_independent_of_gal, mul_smul, chosen_gal_lift_restriction]), restriction_independent_of_gal]
  apply Units.ext
  rw [unit_sum_mod_p, galois_unit_coeq, galois_unit_coeq, galois_unit_coeq, AlgEquiv.mul_apply]

private theorem archimedean_unit_log_negative_at_other (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((unit_sum_mod_p (K := K) w : Mˣ) : M)) < 0 := by
  have kernel_nonzero : (choose_gal_lift (K := K) w)⁻¹ • w' ≠ orbit_representative_infinite_place (K := K) w := by
    intro h'
    apply h
    rw [← chosen_gal_lift_restriction (K := K) w, ← h', smul_inv_smul]
  have := unit_log_negative_at_other_places (K := K) (orbit_representative_infinite_place (K := K) w) _ kernel_nonzero
  rw [InfinitePlace.smul_apply] at this
  simpa [unit_sum_mod_p, galois_unit_coeq, AlgEquiv.aut_inv] using this

private noncomputable def product_of_archimedean_units (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, unit_sum_mod_p (K := K) w ^ f w

private theorem product_unit_in_target (f : InfinitePlace M → ℤ) : product_of_archimedean_units (K := K) f ∈ image_of_oeM_units M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (archimedean_unit_in_target w) _

private noncomputable def wp_add_monoid_hom : degree_zero_divisors (InfinitePlace M) →+ Additive (image_of_oeM_units M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ), product_unit_in_target (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change product_of_archimedean_units (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ) * product_of_archimedean_units (K := K) (g : InfinitePlace M → ℤ)
    simp only [product_of_archimedean_units, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem homomorphism_coeval (f : degree_zero_divisors (InfinitePlace M)) :
    ((Additive.toMul (wp_add_monoid_hom (K := K) f) : image_of_oeM_units M) : Mˣ) = product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem log_unit_product_formula (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((unit_sum_mod_p (K := K) w : Mˣ) : M)) := by
  rw [product_of_archimedean_units, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem galois_action_on_character_group (σ : Gal(M/K)) :
    ∃ ψ : degree_zero_divisors (InfinitePlace M) →+ Additive (image_of_oeM_units M),
      (∀ f, ψ (restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (degree_zero_divisors (InfinitePlace M))
          (permutation_preserves_mean_zero _) f) =
        endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨wp_add_monoid_hom (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change product_of_archimedean_units (K := K) (fun w => (f : InfinitePlace M → ℤ) (galois_perm_of_infinite_places K M σ w)) =
      galois_unit_homomorphism K M σ (product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ))
    rw [product_of_archimedean_units, product_of_archimedean_units, map_prod]
    simp only [map_zpow, archimedean_unit_galois_equivariance]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [galois_perm_of_infinite_places, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (wp_add_monoid_hom (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (wp_add_monoid_hom (K := K) f))).mp hfin
      exact (image_of_oeM_units M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((product_of_archimedean_units (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := zero_sum_matrix_kernel_trivial
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((unit_sum_mod_p (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (archimedean_unit_log_negative_at_other w w' h))
      (fun w => by
        obtain ⟨v, boolean_component_weight⟩ := archimedean_unit_in_target (K := K) w
        rw [← boolean_component_weight]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := log_unit_product_formula (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((unit_sum_mod_p (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((unit_sum_mod_p (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end lifting_hypotheses

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
