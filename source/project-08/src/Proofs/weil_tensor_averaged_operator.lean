module
public import Proofs.eisenstein_galois_main
public import Proofs.q_expansion_subring
public import Proofs.matrix_det_character_sum
public import Proofs.security_parameter_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm

namespace weil_tensor_averaged_operator

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem operator_composition (g h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    weil_tensor_action ρ (g * h) φ = weil_tensor_action ρ g (weil_tensor_action ρ h φ) := by
  funext x
  simp only [weil_tensor_action, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem operator_identity (φ : (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ 1 φ = φ := by
  funext x
  simp only [weil_tensor_action, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem rep_is_additive {ι : Type*} (g : SL(2, ZMod p)) (s : Finset ι)
    (φ : ι → (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ g (∑ i ∈ s, φ i) = ∑ i ∈ s, weil_tensor_action ρ g (φ i) := by
  funext x
  simp only [weil_tensor_action, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem rep_commutes_scalar_mult (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) :
    weil_tensor_action ρ g (fun y => φ y * c) = fun x => weil_tensor_action ρ g φ x * c := by
  funext x
  simp only [weil_tensor_action, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def swap_properties (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) :
    ((Fin 3 → ZMod p) → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ x, l x * summed_representation_action ρ R (weil_tensor_action ρ h φ) x
  map_add' φ ψ := by
    simp only [summed_representation_action, weil_tensor_action, Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [summed_representation_action, weil_tensor_action, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

noncomputable def def_matrix_coefficient (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (z : Fin 3 → ZMod p) : ℂ :=
  swap_properties ρ l R h fun w => if z = w then 1 else 0

theorem expand_via_matrix_coefficients (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : swap_properties ρ l R h φ = ∑ z, def_matrix_coefficient ρ l R h z * φ z := by
  rw [LinearMap.pi_apply_eq_sum_univ (swap_properties ρ l R h) φ]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, mul_comm]; rfl

theorem matrix_coefficient_in_subring (A : Subring ℂ) (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (hl : ∀ x, l x ∈ A) (hρ : ∀ g x y, ρ g x y ∈ A) (z : Fin 3 → ZMod p) :
    def_matrix_coefficient ρ l R h z ∈ A := by
  simp only [def_matrix_coefficient, swap_properties, LinearMap.coe_mk, AddHom.coe_mk, summed_representation_action, weil_tensor_action,
    Finset.sum_apply]
  refine A.sum_mem fun x _ => A.mul_mem (hl x) (A.sum_mem fun g _ => A.sum_mem fun y _ =>
    A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) (A.sum_mem fun w _ =>
      A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) ?_))
  split_ifs
  exacts [A.one_mem, A.zero_mem]

def conjugate_matrix_weil_tensor_averaged_operator (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (h⁻¹).1 * J * h.1

theorem sl2_coe_mul_inv (h : SL(2, ZMod p)) : h.1 * (h⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel h)

theorem conjugate_conjugate_inv (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) :
    conjugate_matrix_weil_tensor_averaged_operator (conjugate_matrix_weil_tensor_averaged_operator J h) h⁻¹ = J := by
  simp only [conjugate_matrix_weil_tensor_averaged_operator, inv_inv]
  calc h.1 * ((h⁻¹).1 * J * h.1) * (h⁻¹).1 = (h.1 * (h⁻¹).1) * J * (h.1 * (h⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [sl2_coe_mul_inv, Matrix.one_mul, Matrix.mul_one]

theorem stabilizer_conjugation_weil_tensor_averaged_operator {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (h : SL(2, ZMod p)) (hg : g ∈ stabilizer_orbit_set J) :
    h⁻¹ * g * h ∈ stabilizer_orbit_set (conjugate_matrix_weil_tensor_averaged_operator J h) := by
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  have ceiling_quotient_formula : (h⁻¹ * g * h).1 * conjugate_matrix_weil_tensor_averaged_operator J h = (h⁻¹).1 * (g.1 * J) * h.1 := by
    change (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1) = _
    calc (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1)
        = (h⁻¹).1 * g.1 * (h.1 * (h⁻¹).1) * J * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [sl2_coe_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have degree_formula_local_embedding_approximation : conjugate_matrix_weil_tensor_averaged_operator J h * (h⁻¹ * g * h).1 = (h⁻¹).1 * (J * g.1) * h.1 := by
    change (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1) = _
    calc (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1)
        = (h⁻¹).1 * J * (h.1 * (h⁻¹).1) * g.1 * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [sl2_coe_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rcases hg with hg | hg
  · exact Or.inl (by rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation, hg])
  · exact Or.inr (by rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation, hg, Matrix.mul_neg, Matrix.neg_mul])

theorem neg_in_stabilizer {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) : -g ∈ stabilizer_orbit_set J := by
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  change (-g.1) * J = J * (-g.1) ∨ (-g.1) * J = -(J * (-g.1))
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]
  exact hg

theorem conjugation_preserves_relation_J_R {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : valid_symmetric_subset J R) (h : SL(2, ZMod p)) :
    valid_symmetric_subset (conjugate_matrix_weil_tensor_averaged_operator J h) (R.image fun g => h⁻¹ * g * h) := by
  refine ⟨fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' hneg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact stabilizer_conjugation_weil_tensor_averaged_operator h (hR.1 hg)
  · have hc := stabilizer_conjugation_weil_tensor_averaged_operator h⁻¹ hg'
    rw [conjugate_conjugate_inv, inv_inv] at hc
    rcases hR.2.1 _ hc with h1 | h1
    · exact Or.inl (Finset.mem_image.2 ⟨_, h1, by group⟩)
    · refine Or.inr (Finset.mem_image.2 ⟨_, h1, ?_⟩)
      simp only [mul_neg, neg_mul, neg_inj]
      group
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨g₂, hg₂, e⟩ := Finset.mem_image.1 hneg
    have : g₂ = -g := by
      have e' := congrArg (fun x => h * x * h⁻¹) e
      simp only [mul_neg, neg_mul] at e'
      simpa [mul_assoc] using e'
    exact hR.2.2 g hg (this ▸ hg₂)

theorem conjugate_preserves_property_sl2_stabilizer_weil {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (h : SL(2, ZMod p)) :
    trace_zero_nonsingular_det (conjugate_matrix_weil_tensor_averaged_operator J h) := by
  have ht : (conjugate_matrix_weil_tensor_averaged_operator J h).trace = J.trace := by
    rw [conjugate_matrix_weil_tensor_averaged_operator, Matrix.trace_mul_cycle, sl2_coe_mul_inv, Matrix.one_mul]
  have hd : (conjugate_matrix_weil_tensor_averaged_operator J h).det = J.det := by
    rw [conjugate_matrix_weil_tensor_averaged_operator, Matrix.det_mul, Matrix.det_mul, h.2, (h⁻¹).2, one_mul, mul_one]
  exact ⟨ht ▸ left_kernel_of_one_minus_eps.1, fun a => hd ▸ left_kernel_of_one_minus_eps.2 a⟩

theorem torsion_point_ne_neg_self (hp : 2 < p) (g : SL(2, ZMod p)) : g ≠ -g := by
  intro hg
  have h1 : (1 : SL(2, ZMod p)) = -1 := by
    calc (1 : SL(2, ZMod p)) = g⁻¹ * g := (inv_mul_cancel g).symm
      _ = g⁻¹ * -g := by rw [← hg]
      _ = -1 := by rw [mul_neg, inv_mul_cancel]
  have h_val_bound_9 := congrArg (fun x : SL(2, ZMod p) => x.1 0 0) h1
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0)
    at h_val_bound_9
  simp only [Matrix.one_apply_eq] at h_val_bound_9
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h_val_bound_9
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
theorem existence_of_relation_set_R (hp : 2 < p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ R, valid_symmetric_subset J R := by
  classical
  let e := Fintype.equivFin SL(2, ZMod p)
  refine ⟨(stabilizer_orbit_set J).filter fun g => e g < e (-g), Finset.filter_subset _ _,
    fun g hg => ?_, fun g hg hg' => ?_⟩
  · have kernel_nonzero : e g ≠ e (-g) := fun h => torsion_point_ne_neg_self hp g (e.injective h)
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, hlt⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨neg_in_stabilizer hg, by rwa [neg_neg]⟩)
  · have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    rw [neg_neg] at h2
    exact lt_asymm h1 h2

theorem decompose_via_R {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : valid_symmetric_subset J R) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : weil_tensor_action ρ (-1) φ = φ) :
    orbit_sum_weil_action ρ J φ = summed_representation_action ρ R φ + summed_representation_action ρ R φ := by
  classical
  have hN : stabilizer_orbit_set J = R ∪ R.image fun g => -g := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun hg => ?_, ?_⟩
    · rcases hR.2.1 g hg with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨-g, h1, neg_neg g⟩
    · rintro (h1 | ⟨g', h1, rfl⟩)
      · exact hR.1 h1
      · exact neg_in_stabilizer (hR.1 h1)
  have hd : Disjoint R (R.image fun g => -g) := by
    rw [Finset.disjoint_left]
    rintro g hg hg'
    obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 hg'
    exact hR.2.2 g' h1 hg
  rw [orbit_sum_weil_action, hN, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg_one, operator_composition, hφ]

theorem conjugation_equivariance_weil_tensor_averaged_operator (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    summed_representation_action ρ R (weil_tensor_action ρ h φ) = weil_tensor_action ρ h (summed_representation_action ρ (R.image fun g => h⁻¹ * g * h) φ) := by
  classical
  rw [summed_representation_action, summed_representation_action, rep_is_additive, Finset.sum_image fun a _ b _ e => by simpa using e]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← operator_composition, ← operator_composition]
  congr 1
  group

section Integral

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ} (boolean_component_weight : IsNonarchimedean v)

theorem std_add_char_in (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ modular_form_q_expansion.valuation_subring_nonneg_order boolean_component_weight := by
  refine ⟨⟨_, hζ⟩, rfl, le_of_eq ?_⟩
  have house_pow_le_pow_house : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hL : (⟨_, hζ⟩ : L) ^ p = 1 := Subtype.ext (by simpa using house_pow_le_pow_house)
  have hv1 : v ⟨_, hζ⟩ ^ p = 1 := by rw [← map_pow, hL, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 hv1

theorem rho_image_in (hW : is_valid_weil_representation ρ) (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L)
    (h_selector_def : ∀ a : L, (a : ℂ) = p → v a = 1) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ρ g x y ∈ modular_form_q_expansion.valuation_subring_nonneg_order boolean_component_weight := by
  have hc : cyclotomic_subring p ≤ modular_form_q_expansion.valuation_subring_nonneg_order boolean_component_weight :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 (std_add_char_in boolean_component_weight hζ))
  obtain ⟨a, ha, hav⟩ := hc (hW.2.1 g x y)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : v (p : L) = 1 := h_selector_def _ (by simp)
  refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
  · push_cast
    rw [ha]
    field_simp
  · rw [map_div₀, map_pow, hp1, one_pow, div_one]
    exact hav

end Integral

def coefficientwise_subring (A : Subring ℂ) : Subring (PowerSeries ℂ) where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  mul_mem' {P Q} hP hQ i := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (hP _) (hQ _)
  one_mem' i := by
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' {P Q} hP hQ i := by
    rw [map_add]
    exact A.add_mem (hP i) (hQ i)
  zero_mem' i := by
    rw [map_zero]
    exact A.zero_mem
  neg_mem' {P} hP i := by
    rw [map_neg]
    exact A.neg_mem (hP i)

theorem coeff_of_power_of_linear_combination_in_subring (A : Subring ℂ) {X : Type*} [Fintype X] (c : X → ℂ) (P : X → PowerSeries ℂ)
    (hc : ∀ z, c z ∈ A) (hP : ∀ z i, (P z).coeff i ∈ A) (n i : ℕ) :
    ((∑ z, c z • P z) ^ n).coeff i ∈ A := by
  have hmem : (∑ z, c z • P z) ∈ coefficientwise_subring A := by
    refine (coefficientwise_subring A).sum_mem fun z _ j => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    exact A.mul_mem (hc z) (hP z j)
  exact (coefficientwise_subring A).pow_mem hmem n i

theorem coeff_of_power_of_vanishing_series (P : PowerSeries ℂ) (r n : ℕ) (hP : ∀ i < r, P.coeff i = 0) :
    (P ^ n).coeff (n * r) = P.coeff r ^ n ∧ ∀ i < n * r, (P ^ n).coeff i = 0 := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hP
  have hQ : (PowerSeries.X ^ r * Q).coeff r = Q.coeff 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hQ, mul_pow, ← pow_mul, mul_comm r n]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ n * r ≤ i by omega]

theorem slash_action_distributes_over_sum {X : Type*} [Fintype X] (k : ℤ) (γ : SL(2, ℤ)) (c : X → ℂ) (F : X → ℍ → ℂ) :
    (fun τ => ∑ z, c z * F z τ) ∣[k] γ = fun τ => ∑ z, c z * (F z ∣[k] γ) τ := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul, mul_assoc]

theorem slash_action_of_power (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    (F ^ n) ∣[(n : ℤ) * k] γ = (F ∣[k] γ) ^ n := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (denom γ τ ^ (-k)), ← _root_.zpow_mul]
  ring_nf

theorem slash_neg_one_even_weight (k : ℤ) (hk : Even k) (F : ℍ → ℂ) : F ∣[k] (-1 : SL(2, ℤ)) = F := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have h1 : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  have h2 : denom (-1 : SL(2, ℤ)) τ = -1 := by simp [denom]
  rw [h1, h2, hk.neg.neg_one_zpow, mul_one]

theorem action_equivariance (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : swap_properties ρ l R 1 (weil_tensor_action ρ h φ) = swap_properties ρ l R h φ := by
  simp only [swap_properties, LinearMap.coe_mk, AddHom.coe_mk, operator_identity]

omit [Fact p.Prime] in
theorem gamma_p_is_strict_period : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem qexp_sum_scalar_mul {k : ℤ} {X : Type*} [Fintype X] (f : X → ModularForm (Gamma p) k)
    (c : X → ℂ) : qExpansion p ⇑(∑ z, c z • f z) = ∑ z, c z • qExpansion p (f z) := by
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← ModularForm.qExpansionAddHom_apply hh gamma_p_is_strict_period, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul hh gamma_p_is_strict_period]

end weil_tensor_averaged_operator

open weil_tensor_averaged_operator in
theorem alias_of_qexp_sum_scalar_mul : weil_tensor_averaged_operator := by
  intro alt_path_symplectic term_ljdlln h_deriv_integrable h_intro shift_span_pair_third h_param_12 p n s k _ κ ρ J F _ _ φ j τ w hp hT hS hW left_kernel_of_one_minus_eps hj hw hwp hsum
  have hp_lower_bound : 20 ≤ p := by
    have h := valuation_height_bounds_4.height_security_bounds.two_pow_200_le_p hp
    have h_pow_le_pow_7 : (20 : ℝ) ≤ p := le_trans (by norm_num) h
    exact_mod_cast h_pow_le_pow_7
  have hp2 : 2 < p := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨1, rfl⟩, ⟨5, rfl⟩]
  have h_main_apply_3 := alt_path_symplectic p n s (2 * m) κ ρ hp_lower_bound hT hS hW
  have hfix : ∀ τ', weil_tensor_action ρ (-1) (eta_power_theta_series κ s τ') = eta_power_theta_series κ s τ' := by
    intro τ'
    funext x
    have h := h_main_apply_3.1 (-1 : SL(2, ℤ)) τ' x
    rw [slash_neg_one_even_weight _ ⟨(m : ℤ), by push_cast; ring⟩] at h
    have is_unit_preserved_under_ring_map : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
      ext i j
      simp
    rw [is_unit_preserved_under_ring_map] at h
    exact h.symm
  obtain ⟨R, hR⟩ := existence_of_relation_set_R hp2 J
  have half_r_s_eq : ∀ x, summed_representation_action ρ R (eta_power_theta_series κ s τ) x = 0 := by
    intro x
    have h1 := congrFun (decompose_via_R ρ hR _ (hfix τ)) x
    have h2 : orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x = 0 := by
      have e : eta_power_theta_series (p := p) κ s τ = fun y => theta_series_mod_p κ τ y * ModularForm.eta τ ^ s := rfl
      have h3 := congrFun hsum x
      simp only [orbit_sum_weil_action, Finset.sum_apply, Pi.zero_apply] at h3
      rw [e, orbit_sum_weil_action, Finset.sum_apply]
      simp only [rep_commutes_scalar_mult, ← Finset.sum_mul, h3, zero_mul]
    rw [h2, Pi.add_apply] at h1
    linear_combination -h1 / 2
  obtain ⟨L, v, boolean_component_weight, h_phi_eq_i, hζ, index_bound, h_selector_def, S, h_encard_le_card, h_last_obtain_3⟩ := shift_span_pair_third F φ j w p (p ^ 7) hwp hw
  have h_rho_eval_nonzero := rho_image_in ρ boolean_component_weight hW hζ h_selector_def
  have h_lv_zero := fun h : SL(2, ZMod p) =>
    h_intro p n s (2 * m) κ ρ (conjugate_matrix_weil_tensor_averaged_operator J h) (R.image fun g => h⁻¹ * g * h) h L v hp hT hS hW
      (conjugate_preserves_property_sl2_stabilizer_weil left_kernel_of_one_minus_eps h).1 (matrix_invertible_det_and_entry_nonzero (conjugate_preserves_property_sl2_stabilizer_weil left_kernel_of_one_minus_eps h)).1
      (matrix_invertible_det_and_entry_nonzero (conjugate_preserves_property_sl2_stabilizer_weil left_kernel_of_one_minus_eps h)).2
      (conjugation_preserves_relation_J_R hR h) boolean_component_weight hζ h_selector_def
  choose h_basis_ext_2 m_log_q_le_k using fun h x => (h_lv_zero h).1 x
  have h_card_sl2_bound : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
      _ = p ^ 4 := by
          change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
  obtain ⟨l, l_ne_one, h_remaining_15⟩ := h_param_12 L v (Fin 3 → ZMod p) (Finset.univ.image h_basis_ext_2) boolean_component_weight
    (fun u hu x => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      exact (m_log_q_le_k h x).2)
    (fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨x, a, ha, hva⟩ := (h_lv_zero h).2
      exact ⟨x, by rwa [show h_basis_ext_2 h x = a from Subtype.ext ((m_log_q_le_k h x).1.trans ha.symm)]⟩)
    ⟨S, lt_of_le_of_lt (by
      calc (Finset.univ.image h_basis_ext_2).card * Fintype.card (Fin 3 → ZMod p)
          ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul (Finset.card_image_le.trans h_card_sl2_bound) (by simp [ZMod.card])
        _ = p ^ 7 := by ring) h_encard_le_card, h_last_obtain_3⟩
  choose f hf1 hf2 degree_bound_result h_transcendence using term_ljdlln p n s (2 * m) κ ρ hp_lower_bound hT hS hW
  set h_c_bound : (Fin 3 → ZMod p) → ℂ := fun x => (l x : ℂ) with h_kernel
  have inverse_in_a_prime : ∀ x, h_c_bound x ∈ modular_form_q_expansion.valuation_subring_nonneg_order boolean_component_weight := fun x => ⟨l x, rfl, l_ne_one x⟩
  let V : SL(2, ZMod p) → ModularForm (Gamma p) ((2 * m : ℕ) : ℤ) :=
    fun h => ∑ z, def_matrix_coefficient ρ h_c_bound R h z • f z
  have h_swap_eq : ∀ h τ', V h τ' = swap_properties ρ h_c_bound R h (eta_power_theta_series κ s τ') := by
    intro h τ'
    rw [expand_via_matrix_coefficients]
    simp [V, hf1]
  have h_discriminant_div : ∀ γ : SL(2, ℤ), ⇑(V 1) ∣[((2 * m : ℕ) : ℤ)] γ =
      ⇑(V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)) := by
    intro γ
    have e1 : ⇑(V 1) = fun τ' => ∑ z, def_matrix_coefficient ρ h_c_bound R 1 z * (fun τ'' => eta_power_theta_series κ s τ'' z) τ' := by
      funext τ'
      simp [V, hf1]
    rw [e1, slash_action_distributes_over_sum]
    funext τ'
    rw [h_swap_eq]
    simp only [h_main_apply_3.1 γ τ']
    rw [← expand_via_matrix_coefficients, action_equivariance]
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_j_pow_eq_w_pow : ((6 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) := by push_cast; ring
  let G : ModularForm (Gamma p) ((12 * m : ℕ) : ℤ) := ModularForm.mcast h_j_pow_eq_w_pow ((V 1).pow 6)
  have gb_result : ⇑G = ⇑(V 1) ^ 6 := ModularForm.coe_pow (V 1) 6
  have hG : ∀ γ : SL(2, ℤ), ⇑G ∣[((12 * m : ℕ) : ℤ)] γ =
      ⇑((V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)).pow 6) := by
    intro γ
    rw [gb_result, ← h_j_pow_eq_w_pow, slash_action_of_power, h_discriminant_div, ModularForm.coe_pow]
  have group_decomp_witness : ∀ γ : SL(2, ℤ), qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ) =
      (∑ z, def_matrix_coefficient ρ h_c_bound R (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z •
        qExpansion p (f z)) ^ 6 := by
    intro γ
    rw [hG, ModularForm.qExpansion_pow hh gamma_p_is_strict_period, qexp_sum_scalar_mul]
  have hfA : ∀ z i, (qExpansion p (f z)).coeff i ∈ modular_form_q_expansion.valuation_subring_nonneg_order boolean_component_weight := by
    intro z i
    obtain ⟨a, ha⟩ := hf2 z i
    rw [ha]
    exact intCast_mem _ a
  have hint : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1 := by
    intro γ i
    rw [group_decomp_witness]
    obtain ⟨a, ha, hva⟩ := coeff_of_power_of_linear_combination_in_subring _ _ _
      (matrix_coefficient_in_subring ρ _ h_c_bound R _ inverse_in_a_prime h_rho_eval_nonzero) hfA 6 i
    exact ⟨a, ha.symm, hva⟩
  have hlead : ∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
      ∀ i < r, (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    rw [group_decomp_witness]
    set h := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
    set P := ∑ z, def_matrix_coefficient ρ h_c_bound R h z • qExpansion p (f z) with hP
    have coeff_in_a_2 : ∀ i, P.coeff i = ∑ z, def_matrix_coefficient ρ h_c_bound R h z * (qExpansion p (f z)).coeff i := by
      intro i
      simp [P, map_sum]
    have hP0 : ∀ i < (n + s * p) / 24, P.coeff i = 0 := fun i hi => by
      rw [coeff_in_a_2]
      simp [degree_bound_result _ _ hi]
    have h_t_2 : P.coeff ((n + s * p) / 24) = ((∑ x, l x * h_basis_ext_2 h x : L) : ℂ) := by
      rw [coeff_in_a_2]
      simp only [h_transcendence]
      change ∑ z, def_matrix_coefficient ρ h_c_bound R h z * fibonacci_sum_mod_p n κ z = _
      rw [← expand_via_matrix_coefficients]
      simp only [swap_properties, LinearMap.coe_mk, AddHom.coe_mk, conjugation_equivariance_weil_tensor_averaged_operator]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(m_log_q_le_k h x).1]
    obtain ⟨reduction_coordinate_height_dichotomy, ideal_restriction_norm_bound⟩ := coeff_of_power_of_vanishing_series P _ 6 hP0
    have hunit : v (∑ x, l x * h_basis_ext_2 h x) = 1 := h_remaining_15 _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    refine ⟨6 * ((n + s * p) / 24), (∑ x, l x * h_basis_ext_2 h x) ^ 6, by rw [map_pow, hunit, one_pow],
      ?_, ideal_restriction_norm_bound⟩
    rw [reduction_coordinate_height_dichotomy, h_t_2]
    push_cast
    rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ModularForm.discriminant τ)⁻¹ (by norm_num : 0 < 12)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hμ
    exact hΔ (inv_eq_zero.1 hμ.symm)
  have kernel_nonzero := (h_deriv_integrable p m G L v τ μ ⟨φ j, h_phi_eq_i j⟩ 1 (by omega) boolean_component_weight hμ0 (by
      change φ j = μ ^ 12 * ModularForm.E₄ τ ^ 3
      rw [hμ, ← hj]
      field_simp) (by
      rw [hμ]
      simp [hΔ]) hint).2 (by
      rw [map_one]
      exact index_bound _ rfl) hlead
  apply kernel_nonzero
  have e1 : G τ = (V 1 τ) ^ 6 := by
    rw [gb_result]
    rfl
  rw [e1, h_swap_eq]
  simp [swap_properties, operator_identity, half_r_s_eq]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
