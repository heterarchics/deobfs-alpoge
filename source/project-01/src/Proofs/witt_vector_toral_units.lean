module

public import Proofs.witt_filtration_zeta_map
import Proofs.mv_power_series_hom

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → filtration_pair M) (D : ℕ)

def adjusted_weight (w : ZMod (p ^ n)) : (weighted_family M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def conjugated_toral_element (w : ZMod (p ^ n)) (τ : K) : (weighted_family M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * adjusted_weight L D w * (L 0).tor p D (Units.mk0 τ h)
def witt_vector_unit (ξ : WittVector p K) : (weighted_family M)ˣ :=
  (List.ofFn fun j : Fin n => conjugated_toral_element L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem conjugated_toral_at_zero (w : ZMod (p ^ n)) : conjugated_toral_element L D w 0 = 1 := dite_eq_left rfl

theorem units_map_witt_poly_commutes_hom {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (conjugated_toral_element L D w τ) = conjugated_toral_element (fun z => (L z).map h) D w τ := by
  unfold conjugated_toral_element adjusted_weight
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, filtration_pair.torus_map_commutes_with_homomorphism _ h]

private def central_stabilizer_subalgebra : Subalgebra K (weighted_family M) where
  carrier := {x | (∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).is_orthogonal_at_level T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one_2 T).smul a⟩

private theorem teichmuller_in_central_subalgebra (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).fin_succ_is_type_fn f ∈ central_stabilizer_subalgebra L :=
  ⟨fun _ h => (h z f).symm, fun _ h => filtration_pair.stab_lift (h z) f⟩

private theorem closure_under_group_products {G : orthogonal_decomposition_probabilistic_independence_bounds M} (hπ : ∀ a, G.π a ∈ central_stabilizer_subalgebra L) (x : weighted_family M)
    (h : ∀ a b, G.π a * x * G.π b ∈ central_stabilizer_subalgebra L) : x ∈ central_stabilizer_subalgebra L := by
  refine ⟨fun φ hφ => peeling_divided_power_structure.cancel_pi_left_right G fun a b => ?_, fun T hT => G.stab_of_conjugates fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem existence_ghost_map_decomposition (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero) : ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G.π i = (L 0).probability_x p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, adic_power_series_hom.is_adic_power_series_pair G (central_stabilizer_subalgebra L) (fun τ => (conjugated_toral_element L D w (τ j)).1) c) ∧
      ∃ c, adic_power_series_hom.is_adic_power_series_pair G (central_stabilizer_subalgebra L) (fun τ => (conjugated_toral_element L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).filtration_from_filtration_pair hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, bounded_complexity_function_composition, -, valuation_lt_of_unit_mul⟩ := (L (w * 2⁻¹)).filtration_from_filtration_pair hp D
  have equiv_centers : ∀ i, G'.B_lt_C i = G.B_lt_C i := fun i => by rw [lt, valuation_lt_of_unit_mul, hL]
  have hπ : ∀ a, G.π a ∈ central_stabilizer_subalgebra L := fun a => π a ▸ teichmuller_in_central_subalgebra L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.fin_succ_is_type_fn fun i => (t : K) ^ i := fun t => (fn _).symm
  have eval_exponential_tensor : ∀ (u : (weighted_family M)ˣ) (f : K → (weighted_family M)ˣ), u.1 ∈ central_stabilizer_subalgebra L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, adic_power_series_hom.is_adic_power_series_pair G (central_stabilizer_subalgebra L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine adic_power_series_hom.is_adic_pair_single_var (f := fun t => (f t).1) (closure_under_group_products L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact adic_power_series_hom.zero_scaling_identity up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact adic_power_series_hom.teichmuller_scaling_identity up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have d_tau_bound_inequality : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have h_tor_lift_eq : ((L 0).tor p D (-1)).1 = G.fin_succ_is_type_fn s := by simp only [tor, s]
  have h_tor_eq_lift : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.fin_succ_is_type_fn s := by
    simp only [filtration_pair.tor_coe, bounded_complexity_function_composition, s]
  have val : (adjusted_weight L D w).1 = G'.fin_succ_is_type_fn s * G.fin_succ_is_type_fn s := by rw [adjusted_weight, Units.val_mul, h_tor_lift_eq, h_tor_eq_lift]
  have val' : (adjusted_weight L D w)⁻¹.1 = G.fin_succ_is_type_fn s * G'.fin_succ_is_type_fn s := by
    rw [adjusted_weight, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, h_tor_lift_eq, h_tor_eq_lift]
  have mem₀ : G.fin_succ_is_type_fn s ∈ central_stabilizer_subalgebra L := fn s ▸ teichmuller_in_central_subalgebra L 0 _
  have mem₁ : G'.fin_succ_is_type_fn s ∈ central_stabilizer_subalgebra L := bounded_complexity_function_composition s ▸ teichmuller_in_central_subalgebra L _ _
  have block : ∀ a b, G.π a * (adjusted_weight L D w).1 * G.π b = s b • (G.π a * G'.fin_succ_is_type_fn s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.fin_succ_is_type_fn s), G.lift_right_action, mul_smul_comm]
  have h_pi_decompose : ∀ a b, G.π a * (adjusted_weight L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.fin_succ_is_type_fn s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.lift_left_action, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine eval_exponential_tensor (adjusted_weight L D w) (conjugated_toral_element L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (conjugated_toral_at_zero L D w)
      fun t ht => dite_eq_right ht
    · rw [block, adic_power_series_hom.phi_vanishing_below equiv_centers s h, _root_.smul_zero]
    · rw [block, adic_power_series_hom.phi_diagonal_component equiv_centers, smul_smul, d_tau_bound_inequality, one_smul]
  · refine eval_exponential_tensor (adjusted_weight L D w)⁻¹ (fun t => (conjugated_toral_element L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [conjugated_toral_at_zero, inv_one]) fun t ht => ?_
    · rw [h_pi_decompose, adic_power_series_hom.phi_vanishing_below equiv_centers s h, _root_.smul_zero]
    · rw [h_pi_decompose, adic_power_series_hom.phi_diagonal_component equiv_centers, smul_smul, d_tau_bound_inequality, one_smul]
    · rw [conjugated_toral_element, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem power_series_coefficient_extraction {N : filtration_pair M} {G : orthogonal_decomposition_probabilistic_independence_bounds M} (π : ∀ i, G.π i = N.probability_x p D i) {A : Subalgebra K (weighted_family M)}
    {F : (Fin n → K) → weighted_family M} {c : MvPowerSeries (Fin n) (weighted_family M)} (h : adic_power_series_hom.is_adic_power_series_pair G A F c)
    {f : WittVector p K → weighted_family M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    filtration_data_structure_module_map_teichmuller N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, adic_power_series_hom.hom, Finset.sum_mul, smul_mul_assoc, witt_coefficient_product] using h.poly _ a k

theorem witt_poly_zero_eq_one : witt_vector_unit L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), conjugated_toral_at_zero]
set_option linter.unusedSectionVars false in
theorem witt_poly_truncation_invariance {ξ index_map_x : WittVector p K} (h : ∀ j < n, ξ.coeff j = index_map_x.coeff j) : witt_vector_unit L D ξ = witt_vector_unit L D index_map_x :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem witt_poly_commutes_hom {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (ξ : WittVector p K) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (witt_vector_unit L D ξ) = witt_vector_unit (fun z => (L z).map h) D ξ := by
  rw [witt_vector_unit, witt_vector_unit, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => units_map_witt_poly_commutes_hom L D h _ _)
theorem coefficient_existence (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero) : ∃ co weighted_homog_coeff_homogeneous : (Fin n →₀ ℕ) → weighted_family M,
    filtration_data_structure_module_map_teichmuller (L 0) D (fun ξ => (witt_vector_unit L D ξ).1) co ∧ filtration_data_structure_module_map_teichmuller (L 0) D (fun ξ => (witt_vector_unit L D ξ)⁻¹.1) weighted_homog_coeff_homogeneous ∧
    (∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) → (∀ ξ, Commute φ (witt_vector_unit L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (weighted_homog_coeff_homogeneous I)) ∧
    ∀ T, (∀ z, (L z).is_orthogonal_at_level T) →
      (∀ ξ, Stab (witt_vector_unit L D ξ).1 T ∧ Stab (witt_vector_unit L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (weighted_homog_coeff_homogeneous I) T := by
  obtain ⟨G, π, eval_exponential_tensor⟩ := existence_ghost_map_decomposition L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (conjugated_toral_element L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (conjugated_toral_element L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := adic_power_series_hom.is_adic_pair_list_prod (G := G) (A := central_stabilizer_subalgebra L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (eval_exponential_tensor _ j).1
  obtain ⟨c', hc'⟩ := adic_power_series_hom.is_adic_pair_list_prod (G := G) (A := central_stabilizer_subalgebra L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (eval_exponential_tensor _ j).2
  have val : ∀ ξ, (witt_vector_unit L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [witt_vector_unit, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (witt_vector_unit L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [witt_vector_unit, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, power_series_coefficient_extraction D π hc val, power_series_coefficient_extraction D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end entropy_decomposition_determinant.module_map_teichmuller
