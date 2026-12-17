import Mathlib
import Proofs.field_embedding_height_bound
import Proofs.elliptic_curve_torsion_frame
import Proofs.weierstrass_localization
import Proofs.namespace_membership
import Proofs.torsion_valuation_bounds
import Proofs.division_polynomial_valuation
import Proofs.elliptic_torsion_bound_2
import Proofs.adic_valuation_spectrum
import Proofs.height_one_spectrum_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.height_one_spectrum_construction

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem core_eq_one_at_nondivisible {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (h_submodule_pow_le : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.adic_abv_on_spectrum w (m : F) = 1 := by
  obtain ⟨_, _, _, homogeneous_ideal_mem, ideal_to_etale, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds F w
  refine le_antisymm (homogeneous_ideal_mem m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((ideal_to_etale p hp h_submodule_pow_le).2 m).mp ((homogeneous_ideal_mem m).2.mpr hlt)

theorem ring_hom_preserves_ideal_membership_height_one_spectrum_construction {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (kronecker_delta_index : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.adic_abv_on_spectrum w (φ x) = Core.adic_abv_on_spectrum kronecker_delta_index x ^ c) (p : ℕ) (h_submodule_pow_le : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ kronecker_delta_index.asIdeal := by
  obtain ⟨_, _, _, homogeneous_ideal_mem, _, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds F w
  obtain ⟨_, _, _, integrality_adjoint_kernel, _, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds E kronecker_delta_index
  have h1 : Core.adic_abv_on_spectrum w (p : F) < 1 := by
    have := ((homogeneous_ideal_mem (p : ℤ)).2).mp (by simpa using h_submodule_pow_le)
    simpa using this
  have h2 : Core.adic_abv_on_spectrum kronecker_delta_index (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra independent_on_Z
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp independent_on_Z)))
  have := ((integrality_adjoint_kernel (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem existence_of_suitable_spectrum (h_product_bound_4 : G.dual_valuation_lifting_dual_space_heights)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (residual_vector : Fin 5 → E) (lL x1 parameter_y_at_least_one : L) (h : (augmented_label lL).toAffine.Nonsingular x1 parameter_y_at_least_one)
    (N : ℕ) (hN : 5 ≤ N) (add_order_eq_n_2 : addOrderOf (Point.some x1 parameter_y_at_least_one h) = N)
    (hy : ∀ i, ι (residual_vector i) = tuple_l_a_P_Q_R lL (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)) i)
    (p : ℕ) (hp : p.Prime) (w_nonneg_product : ¬ p ∣ 6 * N) (nested_sum_type_x : ℕ) (hMp : nested_sum_type_x < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (h_submodule_pow_le : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : approx_mod_integer w lL (s lL)) (opaque_X_property_from_group_data : ∀ a : L, Core.adic_abv_on_spectrum w a ≤ 1 → Core.adic_abv_on_spectrum w (s a - a) < 1) :
    ∃ kronecker_delta_index : HeightOneSpectrum (𝓞 (finite_index_full_lattice ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (finite_index_full_lattice ι ((s : L →+* L).comp ι))) ∈ kronecker_delta_index.asIdeal ∧
      Real.log p ≤ Real.log (Core.adic_abv_on_spectrum kronecker_delta_index (finite_index_full_lattice.right ι ((s : L →+* L).comp ι) (residual_vector 0) -
        finite_index_full_lattice.left ι ((s : L →+* L).comp ι) (residual_vector 0)))⁻¹ ∧
      ∀ k ≤ nested_sum_type_x, Core.graded_valuation_witt_vectors kronecker_delta_index (fun i => finite_index_full_lattice.left ι ((s : L →+* L).comp ι) (residual_vector i))
        (fun i => finite_index_full_lattice.right ι ((s : L →+* L).comp ι) (residual_vector i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 parameter_y_at_least_one h
  have h_add_order_eq_n : addOrderOf (Point.some (φ x1) (φ parameter_y_at_least_one) h') = N := by
    rw [← hm', addOrderOf_injective m hm, add_order_eq_n_2]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, add_order_eq_n_2]; omega)
  have hvs : ∀ i, tuple_l_a_P_Q_R (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ parameter_y_at_least_one) h')) i =
      φ (tuple_l_a_P_Q_R lL (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)) i) := by
    intro i
    have := (elliptic_torsion_conjecture.F.ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_2 L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have divisibility_contradiction : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ reduction_coordinate_height_dichotomy =>
    w_nonneg_product (by exact_mod_cast reduction_coordinate_height_dichotomy)
  have h_divisibility_5 : Core.adic_abv_on_spectrum w (2 * (N : L)) = 1 := by
    have := core_eq_one_at_nondivisible w p hp h_submodule_pow_le (2 * N) (fun hd => w_nonneg_product (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.adic_abv_on_spectrum w 3 = 1 := by
    have := core_eq_one_at_nondivisible w p hp h_submodule_pow_le 3 (fun hd => w_nonneg_product (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ nested_sum_type_x, Core.adic_abv_on_spectrum w (k.factorial : L) = 1 := by
    intro k hk
    have := core_eq_one_at_nondivisible w p hp h_submodule_pow_le (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.adic_abv_on_spectrum w lL = 1 := hcong.2.1
  have h1l : Core.adic_abv_on_spectrum w (1 - lL) = 1 := hcong.2.2.1
  have group_action_jet_smoothness : Core.adic_abv_on_spectrum w (φ lL) = 1 := core_val_unit_subtract w hl (hcong.2.2.2 : Core.adic_abv_on_spectrum w (φ lL - lL) < 1)
  have adic_abv_eq_one : Core.adic_abv_on_spectrum w (1 - s lL) = 1 := by
    refine core_val_unit_subtract w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, core_val_neg]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds L w
  have hint := elliptic_torsion_conjecture.C.valuation_ring_torsion_bound_torsion_valuation_bounds_3 L O lL N (by omega) ((hO _).2.mpr h_divisibility_5) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 parameter_y_at_least_one h) (by rw [← add_order_eq_n_2]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.adic_abv_on_spectrum w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.adic_abv_on_spectrum w parameter_y_at_least_one ≤ 1 := (hO parameter_y_at_least_one).1.mp hint.2
  have h_filtration_bound : ∀ k ≤ nested_sum_type_x, Core.graded_valuation_witt_vectors w (tuple_l_a_P_Q_R lL (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)))
      (tuple_l_a_P_Q_R (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ parameter_y_at_least_one) h'))) k := fun k hk =>
    elliptic_torsion_conjecture.L.helper_lemma L w N k lL x1 parameter_y_at_least_one (φ lL) (φ x1) (φ parameter_y_at_least_one) h h' hN add_order_eq_n_2 h_add_order_eq_n h_divisibility_5 h3 (hfac k hk)
      hl h1l group_action_jet_smoothness adic_abv_eq_one (opaque_X_property_from_group_data x1 hx1) (opaque_X_property_from_group_data parameter_y_at_least_one hy1) hs'
  obtain ⟨kronecker_delta_index, c, hc, hwc⟩ := h_product_bound_4 (finite_index_full_lattice ι τ) L (algebraMap (finite_index_full_lattice ι τ) L) w
  have primitive_recursive_primitive_recursive_approximation_3 : (fun i => algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.left ι τ (residual_vector i))) =
      tuple_l_a_P_Q_R lL (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)) := funext hy
  have lie_basis_def : (fun i => algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.right ι τ (residual_vector i))) =
      tuple_l_a_P_Q_R (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ parameter_y_at_least_one) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have valuation_subring_integral : ∀ k ≤ nested_sum_type_x, Core.graded_valuation_witt_vectors kronecker_delta_index (fun i => finite_index_full_lattice.left ι τ (residual_vector i)) (fun i => finite_index_full_lattice.right ι τ (residual_vector i)) k :=
    fun k hk => elliptic_torsion_conjecture.G.height_one_spectrum_transfer_holds_alt (finite_index_full_lattice ι τ) L (algebraMap (finite_index_full_lattice ι τ) L) w kronecker_delta_index c hc hwc _ _ k
      (by rw [primitive_recursive_primitive_recursive_approximation_3, lie_basis_def]; exact h_filtration_bound k hk)
  have hmem := ring_hom_preserves_ideal_membership_height_one_spectrum_construction (algebraMap (finite_index_full_lattice ι τ) L) w kronecker_delta_index c hc hwc p h_submodule_pow_le
  refine ⟨kronecker_delta_index, hmem, ?_, valuation_subring_integral⟩
  set t := finite_index_full_lattice.right ι τ (residual_vector 0) - finite_index_full_lattice.left ι τ (residual_vector 0) with ht
  have hlt : Core.adic_abv_on_spectrum kronecker_delta_index t < 1 := (valuation_subring_integral 0 (Nat.zero_le _)).2.2.1
  have h_residual_eq : ι (residual_vector 0) = lL := by rw [hy 0]; rfl
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (finite_index_full_lattice ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.right ι τ (residual_vector 0)) = s lL := by
      rw [← h_residual_eq]; rfl
    have e2 : algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.left ι τ (residual_vector 0)) = lL := h_residual_eq
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, p_adic_instances, _, chain_link, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds (finite_index_full_lattice ι τ) kronecker_delta_index
  have h_prime_contains := (chain_link p hp hmem).1
  have applied_result := p_adic_instances t hlt
  have hpos : 0 < Core.adic_abv_on_spectrum kronecker_delta_index t := AbsoluteValue.pos _ height_of_finite_family_nonneg
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have aeval_cone_gen_resultant : (Ideal.absNorm kronecker_delta_index.asIdeal : ℝ) ≤ (Core.adic_abv_on_spectrum kronecker_delta_index t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact applied_result
  exact Real.log_le_log hp0 (h_prime_contains.trans aeval_cone_gen_resultant)

end

end elliptic_torsion_conjecture.F.height_one_spectrum_construction
