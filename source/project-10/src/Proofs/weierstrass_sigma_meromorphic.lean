module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

namespace weierstrass_sigma_properties

open Filter Topology

noncomputable def reduce_b_x (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma weierstrass_p_residual_meromorphic : Meromorphic (reduce_b_x W L) := by
  unfold reduce_b_x
  fun_prop

lemma weierstrass_p_residual_analytic_off_lattice {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (reduce_b_x W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold reduce_b_x
  fun_prop

lemma weierstrass_sigma_order_at_zero : meromorphicOrderAt (reduce_b_x W L) 0 = -3 := by
  have hP : meromorphicOrderAt L.weierstrassP 0 = -2 := L.order_weierstrassP 0 (zero_mem _)
  have hP' : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (by rw [hP]; norm_num)
  have hA : (-2 : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP) 0 := by
    classical
    rw [meromorphicOrderAt_smul (by fun_prop) (by fun_prop), meromorphicOrderAt_const, hP]
    split_ifs <;> simp
  have hB : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have h_prod_bound : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have nonsingular_a2_b2 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (nonsingular_a2_b2.trans hB))
  have hsplit : reduce_b_x W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [reduce_b_x, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ h_prod_bound), hP']
  rfl

lemma weierstrass_sigma_eq_inverse_zeta_off_lattice {z : ℂ} (hz : z ∉ L.lattice) :
    elliptic_differential W L z = ((-2 : ℂ) • (reduce_b_x W L)⁻¹) z := by
  simp [elliptic_differential, hz, reduce_b_x, div_eq_mul_inv]

lemma weierstrass_sigma_eventually_eq_inverse_zeta (x : ℂ) : elliptic_differential W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (reduce_b_x W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact weierstrass_sigma_eq_inverse_zeta_off_lattice W L fun h ↦ hz ⟨h, hzx⟩

lemma weierstrass_sigma_meromorphic : Meromorphic (elliptic_differential W L) := fun x ↦
  ((weierstrass_p_residual_meromorphic W L x).inv.const_smul (-2 : ℂ)).congr (weierstrass_sigma_eventually_eq_inverse_zeta W L x).symm

lemma weierstrass_sigma_order_neg_zeta_order (x : ℂ) :
    meromorphicOrderAt (elliptic_differential W L) x = -meromorphicOrderAt (reduce_b_x W L) x := by
  rw [meromorphicOrderAt_congr (weierstrass_sigma_eventually_eq_inverse_zeta W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma weierstrass_sigma_periodic_weierstrass_sigma_properties {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    elliptic_differential W L (z + l) = elliptic_differential W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [elliptic_differential, hz, h₃.2 hz]
  · simp [elliptic_differential, hz, mt h₃.1 hz, h₁, h₂]

lemma weierstrass_zeta_order_finite (x : ℂ) : meromorphicOrderAt (reduce_b_x W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((weierstrass_p_residual_meromorphic W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [weierstrass_sigma_order_at_zero]; exact WithTop.coe_ne_top)

lemma weierstrass_sigma_quasi_periodic_countable {l : ℂ} (hl : l ∉ L.lattice) :
    {z | elliptic_differential W L (z + l) = elliptic_differential W L z}.Countable := by
  have hf := weierstrass_sigma_meromorphic W L
  have h_meromorphic_on : Meromorphic (elliptic_differential W L ∘ (· + l) - elliptic_differential W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (elliptic_differential W L ∘ (· + l) - elliptic_differential W L) 0 ≠ ⊤ := by
    intro htop
    have heq : elliptic_differential W L ∘ (· + l) =ᶠ[𝓝[≠] 0] elliptic_differential W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      weierstrass_sigma_order_neg_zeta_order, weierstrass_sigma_order_neg_zeta_order, weierstrass_sigma_order_at_zero] at h₁
    have hnn := (weierstrass_p_residual_analytic_off_lattice W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (weierstrass_zeta_order_finite W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have cubic_diophantine_bound_for_helper_fn : ∀ u ∈ Set.univ, meromorphicOrderAt (elliptic_differential W L ∘ (· + l) - elliptic_differential W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (h_meromorphic_on.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have h_complement_codiscrete := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (h_meromorphic_on.meromorphicOn (s := Set.univ)) cubic_diophantine_bound_for_helper_fn
  have h_factorization_4 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (elliptic_differential W L ∘ (· + l) - elliptic_differential W L) z = 0}) (U := Set.univ)
      h_complement_codiscrete)
  simpa [sub_eq_zero] using h_factorization_4

end weierstrass_sigma_properties

theorem weierstrass_sigma_main_result : weierstrass_sigma_properties := fun W L ↦
  ⟨weierstrass_sigma_properties.weierstrass_sigma_meromorphic W L, fun _ hl z ↦ weierstrass_sigma_properties.weierstrass_sigma_periodic_weierstrass_sigma_properties W L hl z,
    fun _ hl ↦ weierstrass_sigma_properties.weierstrass_sigma_quasi_periodic_countable W L hl⟩

end valuation_height_bounds_4
