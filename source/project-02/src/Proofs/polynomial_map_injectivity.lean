import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace polynomial_map_injectivity

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem poly_map_injective (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def map_data (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem finsupp_map_ring_hom_commute (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have h_sum_elim_eq_2 : (fun l => ρ (b l) • (F l).map ρ) = fun l => map_data ρ (b l • F l) := by
    funext l
    simp [map_data, map_smul']
  rw [h_sum_elim_eq_2]
  show map_data ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (map_data ρ).map_finsum hfin
  · have hs : (Function.support fun l => map_data ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply poly_map_injective ρ hρ
        rw [show (b l • F l).map ρ = map_data ρ (b l • F l) from rfl, h0]
        exact (map_zero (map_data ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem derivation_transfer (interleaved_element_construction : ring_span_characterization) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : step_function_structure_matrix_step_filtration_foundations S g)
    (hC₀ : C₀.good_hypotheses) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := interleaved_element_construction S g C₀ hC₀
  have hV : (C₀.map ρ).good_hypotheses := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((interleaved_element_construction K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (poly_map_injective ρ hρ ?_)
  rw [finsupp_map_ring_hom_commute ρ hρ]
  exact h1

theorem two_g_dvd_small_g_polynomial_map_injectivity (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end polynomial_map_injectivity

theorem polynomial_map_injectivity : pair_step_bound_to_hahn_liftability := by
  intro cells
  have cl := cells.height_with_iff.jacobian_groupoid_props
  have scaling_factor_existence := cells.height_with_iff.root
  have interleaved_element_construction := cells.height_with_iff.ring_span_char
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : graded_automorphism μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have h_ideal_restriction_norm : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ h_ideal_restriction_norm
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with z_def
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT h_j_bound_5 hC₀ h_eventually_2 hC hD' hμ
  subst hC hD'
  have hB := interleaved_element_construction S g C₀ hC₀
  have hBD := interleaved_element_construction S g D₀ h_eventually_2
  have h_proportionality : (C₀.map ρ).good_hypotheses := (hB.2.2.2.2.2.1 K ρ).1
  have hz_span : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [z_def, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have opaque_X_property_from_group_data : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (opaque_X_property_from_group_data l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (opaque_X_property_from_group_data l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have z0_maps_to_z : z₀.map ρ = z := by
    have exp_nilpotent_intertiner := ((interleaved_element_construction K g _ h_proportionality).1 z).1 hz_span
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := polynomial_map_injectivity.finsupp_map_ring_hom_commute ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := exp_nilpotent_intertiner.symm
  have obtain_conclusion : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← z0_maps_to_z]
    simp
  have z0_in_ring : z₀ ∈ C₀.ring :=
    polynomial_map_injectivity.derivation_transfer interleaved_element_construction ρ hρ C₀ hC₀ z₀ (by rw [z0_maps_to_z]; exact hz_span)
  have h_units_map_eq : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have h_scaled_variance : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← h_units_map_eq, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have h_coeff_relation : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, h_scaled_variance, obtain_conclusion]
  have h_nat_degree_bound_3 : leading_term_at_k (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [h_coeff_relation, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [h_coeff_relation, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := polynomial_map_injectivity.two_g_dvd_small_g_polynomial_map_injectivity hg
    rw [hc, Nat.cast_mul] at h_j_bound_5
    exact isUnit_of_mul_isUnit_left h_j_bound_5
  obtain ⟨Ψ, ⟨hΨ, h_psi_y⟩, -⟩ := scaling_factor_existence S (2 * g) y₀ (by omega) h2g h_nat_degree_bound_3
  obtain ⟨Λ, hΛ, h_mapped_matrix⟩ := ((cl S).2 μ₀).1
  have frac_ring_lift : graded_automorphism μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have z0_eq_smul_y0 : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have h_psi_trans_z0 : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, z0_eq_smul_y0, alg_equiv_smul, h_psi_y, alg_equiv_smul]
    ext n
    rw [HahnSeries.coeff_smul, h_mapped_matrix, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', diagonalize_cover_result, h_phi_exists_3⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) frac_ring_lift).2.2.1 K ρ
  rw [h_units_map_eq] at diagonalize_cover_result
  have h_phi_eq_single_2 : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← z0_maps_to_z, h_phi_exists_3, h_psi_trans_z0]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_cong_fun_eval : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [z_def, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', h_lambda_nonneg_2, h_witness_146⟩ := ((cl K).2 μ⁻¹).1
  have hA : graded_automorphism 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' h_lambda_nonneg_2
    rwa [mul_inv_cancel] at this
  have hA' : graded_automorphism 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' diagonalize_cover_result).2.1 μ⁻¹ Λ' h_lambda_nonneg_2
    rwa [mul_inv_cancel] at this
  let adjoined_root : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have h_finite_support_3 : leading_term_at_k (2 * g) adjoined_root := by
    constructor
    · simp only [adjoined_root, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [adjoined_root, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have h_is_unit : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') adjoined_root = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, alg_equiv_smul, hF, alg_equiv_smul]
    ext n
    rw [HahnSeries.coeff_smul, h_witness_146, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨ker_cod_restrict, -, huniq⟩ := scaling_factor_existence K (2 * g) adjoined_root (by omega) h_is_unit h_finite_support_3
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, eval2_homogeneous_scaling_compatible_embedding_lifting Φ h_cong_fun_eval⟩).trans (huniq _ ⟨hA', eval2_homogeneous_scaling_compatible_embedding_lifting Φ' h_phi_eq_single_2⟩).symm
  have h_isometric_emb : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, frac_ring_lift, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply polynomial_map_injectivity.derivation_transfer interleaved_element_construction ρ hρ D₀ h_eventually_2
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← h_phi_exists_3, h_isometric_emb, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply polynomial_map_injectivity.derivation_transfer interleaved_element_construction ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← h_isometric_emb, h_phi_exists_3, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
