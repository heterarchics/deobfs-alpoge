module

public import Proofs.teichmuller_filtration_lift
import Proofs.power_series_homomorphism

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → filtration_pair M) (D : ℕ)

def toral_base_element (w : ZMod (p ^ n)) : (weighted_family M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def witt_unitary_conjugation (w : ZMod (p ^ n)) (τ : K) : (weighted_family M)ˣ :=
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * toral_base_element L D w * (L 0).tor p D (Units.mk0 τ h)
def witt_unitary_product (ξ : WittVector p K) : (weighted_family M)ˣ :=
  (List.ofFn fun j : Fin n =>
    witt_unitary_conjugation L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem witt_unitary_at_zero_is_one (w : ZMod (p ^ n)) : witt_unitary_conjugation L D w 0 = 1 := by simp [witt_unitary_conjugation]

theorem witt_unitary_natural_in_hom {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (witt_unitary_conjugation L D w τ) = witt_unitary_conjugation (fun z => (L z).map h) D w τ := by
  simp only [witt_unitary_conjugation, toral_base_element]
  split_ifs <;> simp only [map_mul, map_inv, map_one, filtration_pair.tor_map_naturality _ h]

private def commuting_stabilizing_subalgebra : Subalgebra K (weighted_family M) where
  carrier := {x | (∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).is_orthogonal_at_level T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.stab_one T).smul a⟩

private theorem l_z_function_in_subalgebra (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).of_Over_pair f ∈ commuting_stabilizing_subalgebra L :=
  ⟨fun φ h => (h z f).symm, fun T h => filtration_pair.stab_of_distinguished (h z) f⟩

private theorem subalgebra_closure_under_pi {G : orthogonal_decomposition_probabilistic_independence_bounds M} (hπ : ∀ a, G.π a ∈ commuting_stabilizing_subalgebra L) (x : weighted_family M)
    (h : ∀ a b, G.π a * x * G.π b ∈ commuting_stabilizing_subalgebra L) : x ∈ commuting_stabilizing_subalgebra L := by
  refine ⟨fun φ hφ => peeling_divided_power_structure.pi_separation_implies_eq G fun a b => ?_,
    fun T hT => G.stab_conjugation_implies_stab fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem existence_of_group_with_convergence (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero) :
    ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G.π i = (L 0).probability_x p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, adic_power_series_hom.is_adic_power_series_pair G (commuting_stabilizing_subalgebra L) (fun τ => (witt_unitary_conjugation L D w (τ j)).1) c) ∧
      ∃ c, adic_power_series_hom.is_adic_power_series_pair G (commuting_stabilizing_subalgebra L) (fun τ => (witt_unitary_conjugation L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, bilinear_form_neg_left, -, hlt⟩ := (L 0).existence_of_graded_object (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ commuting_stabilizing_subalgebra L := hπ a ▸ l_z_function_in_subalgebra L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.of_Over_pair fun i => (t : K) ^ i := (bilinear_form_neg_left _).symm
  have eval_exponential_tensor (v : (weighted_family M)ˣ) (g : K → (weighted_family M)ˣ) (g_at_base : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (boolean_component_weight : v.1 ∈ commuting_stabilizing_subalgebra L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, adic_power_series_hom.is_adic_power_series_pair G (commuting_stabilizing_subalgebra L) (fun τ => (g (τ j)).1) c :=
    adic_power_series_hom.congruence_single_variable_substitution (f := fun t => (g t).1) (subalgebra_closure_under_pi L hA) hA boolean_component_weight up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [g_at_base, Units.val_one]
        exact adic_power_series_hom.graded_unit_projection_identity up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using adic_power_series_hom.graded_shift_conjugation_identity up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, bilinear_form_neg_right, -, hlt'⟩ := (L (w * 2⁻¹)).existence_of_graded_object (Fact.out : p.Prime).ne_zero D
  have hh i : G'.lower_tail_sup i = G.lower_tail_sup i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have d_tau_bound_inequality a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (toral_base_element L D w).1 = G'.of_Over_pair s * G.of_Over_pair s := by rw [toral_base_element, Units.val_mul, tor, filtration_pair.tor_coe, bilinear_form_neg_right]; rfl
  have e' : (toral_base_element L D w)⁻¹.1 = G.of_Over_pair s * G'.of_Over_pair s := by
    rw [toral_base_element, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, filtration_pair.tor_coe, bilinear_form_neg_right]
    rfl
  have m1 : G.of_Over_pair s ∈ commuting_stabilizing_subalgebra L := bilinear_form_neg_left s ▸ l_z_function_in_subalgebra L 0 _
  have double_poly_map : G'.of_Over_pair s ∈ commuting_stabilizing_subalgebra L := bilinear_form_neg_right s ▸ l_z_function_in_subalgebra L _ _
  have block_diagonal_matrix_house_bound_infrastructure a b : G.π a * (G'.of_Over_pair s * G.of_Over_pair s) * G.π b = s b • (G.π a * G'.of_Over_pair s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.of_Over_pair s), G.right_mul_pi_as_smul, mul_smul_comm]
  have pairing_multiplicativity_on_sum a b : G.π a * (G.of_Over_pair s * G'.of_Over_pair s) * G.π b = s a • (G.π a * G'.of_Over_pair s * G.π b) := by
    rw [← mul_assoc, G.left_mul_pi_as_smul, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.of_Over_pair s * G.π a) = G.π a := by
    rw [adic_power_series_hom.pi_phi_pi_eq_smul hh, smul_smul, d_tau_bound_inequality, one_smul]
  exact ⟨eval_exponential_tensor _ _ (witt_unitary_at_zero_is_one L D w) (fun t ht => by simp [witt_unitary_conjugation, ht]) (e ▸ mul_mem double_poly_map m1)
      (fun a b hab => by rw [e, block_diagonal_matrix_house_bound_infrastructure, adic_power_series_hom.pi_phi_pi_zero_when_lt hh s hab, _root_.smul_zero])
      (fun a => by rw [e, block_diagonal_matrix_house_bound_infrastructure, d]) j,
    eval_exponential_tensor _ (fun t => (witt_unitary_conjugation L D w t)⁻¹) (by simp [witt_unitary_at_zero_is_one]) (fun t ht => by simp [witt_unitary_conjugation, ht, mul_assoc])
      (e' ▸ mul_mem m1 double_poly_map)
      (fun a b hab => by rw [e', pairing_multiplicativity_on_sum, adic_power_series_hom.pi_phi_pi_zero_when_lt hh s hab, _root_.smul_zero])
      (fun a => by rw [e', pairing_multiplicativity_on_sum, d]) j⟩

omit [Fact p.Prime] in
private theorem mvps_coefficient_transfer {N : filtration_pair M} {G : orthogonal_decomposition_probabilistic_independence_bounds M} (π : ∀ i, G.π i = N.probability_x p D i)
    {A : Subalgebra K (weighted_family M)}
    {F : (Fin n → K) → weighted_family M} {c : MvPowerSeries (Fin n) (weighted_family M)} (h : adic_power_series_hom.is_adic_power_series_pair G A F c)
    {f : WittVector p K → weighted_family M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    growth_data_exponential_sum_lattice_energy N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, adic_power_series_hom.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, monomial_product_module_map_teichmuller]⟩

theorem witt_unitary_product_at_zero : witt_unitary_product L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), witt_unitary_at_zero_is_one]
set_option linter.unusedSectionVars false in
theorem witt_unitary_product_respects_truncation {ξ index_map_x : WittVector p K} (h : ∀ j < n, ξ.coeff j = index_map_x.coeff j) :
    witt_unitary_product L D ξ = witt_unitary_product L D index_map_x := by
  simp only [witt_unitary_product, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem units_map_commutes_with_witt_vector_map {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (ξ : WittVector p K) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (witt_unitary_product L D ξ) = witt_unitary_product (fun z => (L z).map h) D ξ := by
  simp only [witt_unitary_product, map_list_prod, List.map_ofFn, Function.comp_def, witt_unitary_natural_in_hom L D h]
theorem existence_of_commuting_stabilizing_coefficients (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero) : ∃ co weighted_homog_coeff_homogeneous : (Fin n →₀ ℕ) → weighted_family M,
    growth_data_exponential_sum_lattice_energy (L 0) D (fun ξ => (witt_unitary_product L D ξ).1) co ∧ growth_data_exponential_sum_lattice_energy (L 0) D (fun ξ => (witt_unitary_product L D ξ)⁻¹.1) weighted_homog_coeff_homogeneous ∧
    (∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) →
      (∀ ξ, Commute φ (witt_unitary_product L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (weighted_homog_coeff_homogeneous I)) ∧
    ∀ T, (∀ z, (L z).is_orthogonal_at_level T) →
      (∀ ξ, Stab (witt_unitary_product L D ξ).1 T ∧ Stab (witt_unitary_product L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (weighted_homog_coeff_homogeneous I) T := by
  obtain ⟨G, hπ, h_admissible_representability⟩ := existence_of_group_with_convergence L D hL
  have val (l : List (weighted_family M)ˣ) : (l.prod : weighted_family M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, adic_power_series_hom.is_adic_power_series_pair G (commuting_stabilizing_subalgebra L)
      (fun τ => (List.ofFn fun j : Fin n =>
        witt_unitary_conjugation L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert adic_power_series_hom.congruence_list_prod (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (witt_unitary_conjugation L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (h_admissible_representability _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, adic_power_series_hom.is_adic_power_series_pair G (commuting_stabilizing_subalgebra L)
      (fun τ => (List.ofFn fun j : Fin n =>
        witt_unitary_conjugation L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert adic_power_series_hom.congruence_list_prod (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (witt_unitary_conjugation L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (h_admissible_representability _ j).2
  exact ⟨_, _, mvps_coefficient_transfer D hπ hc fun _ => rfl, mvps_coefficient_transfer D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end entropy_decomposition_determinant.module_map_teichmuller
