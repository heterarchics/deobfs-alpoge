module

public import Proofs.q_expansion_analyticity
public import Proofs.weakly_holomorphic_finite_dim
public import Proofs.cyclotomic_integral_bounds
public import Proofs.power_series_vanishing
public import Proofs.eisenstein_series_symmetry
public import Proofs.modular_form_differentiability_2

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private theorem sl2_int_map_det_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem map_mul_psi_det_eq_t (g : SL(2, ℤ)) (hψ : ψ.submodule_predicate_via_naturals t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := by
  exact hψ.lift_to_pair_construction g

private theorem map_mul_inv_map_eq_one (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem adjugate_det_eq_t (hψ : ψ.submodule_predicate_via_naturals t) : ψ.adjugate_image_submodule.submodule_predicate_via_naturals t := by
  exact hψ.adjugate_2

private theorem qparam_has_sum_zero_implies_coeff_zero_valuation_height_bounds_5_3 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem qparam_has_sum_unique {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (qparam_has_sum_zero_implies_coeff_zero_valuation_height_bounds_5_3 hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem span_membership_transfer_eisenstein_series_modular_forms {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, qparam_expansion_property p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : qparam_expansion_property p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine qparam_has_sum_unique hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

omit [Fact p.Prime] in
private theorem has_sum_bilinear_qparam_left {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, qparam_expansion_property p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_bilinear_qparam_right {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, qparam_expansion_property p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private theorem mdiff_sum_of_matrix {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def nat_pair_equiv_finsupp_fin_two : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem nat_pair_equiv_finsupp_formula (k l : ℕ) :
    nat_pair_equiv_finsupp_fin_two (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [nat_pair_equiv_finsupp_fin_two]

private noncomputable def mv_power_series_coeff_at_pair (S : subgroup_type p → MvPowerSeries (Fin 2) (teichmuller_ring p))
    (ψ : subgroup_type p) (k l : ℕ) : teichmuller_ring p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem good_coefficient_system.p_adelic_form_expansion_existence (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A) :
    ∃ (zeta_norm_bounds : subgroup_type p → ℕ → ℍ → ℂ) (S : subgroup_type p → MvPowerSeries (Fin 2) (teichmuller_ring p))
      (K r : ℕ) (e : Fin r ≃ {ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1)) (n : ℕ)
      (m : subgroup_type p → Fin r → Fin r → teichmuller_ring p) (R : subgroup_type p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → q_expansion_convergence A (main_formula c ψ m₀ N₀) (S ψ) ∧
        (∀ k, qparam_expansion_property p A (zeta_norm_bounds ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            teichmuller_ring p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, zeta_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            exponent_a c ψ m₀ N₀ then 0
          else zeta_norm_bounds ψ ((k : ℤ) - (exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            exponent_a c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.adjugate_image_submodule)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * zeta_norm_bounds (e i).1.1 (e i).2 τ₁ *
          zeta_norm_bounds (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => zeta_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => zeta_norm_bounds ψ.adjugate_image_submodule l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
          R ψ τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨zeta_norm_bounds, S, hS⟩ := H.exists_sl2equivariant_qexpansion hp ht hA
  have det_eq_t_implies : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k,
      qparam_expansion_property p A (zeta_norm_bounds ψ k) fun j => (mv_power_series_coeff_at_pair S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have h_det_cond : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, qparam_expansion_property p A (fun τ => zeta_norm_bounds ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := map_mul_psi_det_eq_t g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [subgroup_type.mul_assoc_left, map_mul_inv_map_eq_one, subgroup_type.one_mul_submodule] at h
    by_cases hk : (k : ℤ) < exponent_a c ψ m₀ N₀ -
        exponent_a c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => zeta_norm_bounds ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => zeta_norm_bounds ψ k (g • τ)) = zeta_norm_bounds ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (exponent_a c ψ m₀ N₀ -
            exponent_a c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have h_snd_eq_zero : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, zeta_norm_bounds ψ k (g • τ) = zeta_norm_bounds ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, subgroup_type.one_mul_submodule, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × ℕ → ℍ → ℂ := fun x => zeta_norm_bounds x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    weakly_holomorphic_finite_dim (p := p) f A (fun x g => h_det_cond x.1.1 x.1.2 g x.2)
      (fun x g hg τ => h_snd_eq_zero x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, bound_witness, h_bound_13, lin_indep_b⟩ := exists_linearIndependent ℂ (Set.range f)
  have h_b_finite : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (bound_witness x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype lin_indep_b
    exact Set.finite_coe_iff.mp hli.finite
  have h_surjective_4 : ∀ a ∈ B, ∃ x, f x = a := fun a ha => bound_witness ha
  choose idx hidx using h_surjective_4
  set K : ℕ := h_b_finite.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with h_k_def_2
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (h_b_finite.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1))) ≃
      {ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => zeta_norm_bounds (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1))) → ℕ → teichmuller_ring p :=
    fun i j => mv_power_series_coeff_at_pair S (e i).1.1 (e i).2 j
  have hb : ∀ i, qparam_expansion_property p A (b i) fun j => (β i j : ℂ) :=
    fun i => det_eq_t_implies _ (e i).1.2 _
  have h_deformation : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := h_bound_13 ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have height_bound_bilinear : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k, (fun l => (mv_power_series_coeff_at_pair S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => span_membership_transfer_eisenstein_series_modular_forms hb (det_eq_t_implies ψ hψ k) (h_deformation (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k l,
      mv_power_series_coeff_at_pair S ψ k l = mv_power_series_coeff_at_pair S ψ.adjugate_image_submodule l k := by
    intro ψ hψ k l
    have analytic_at_zero : ψ.adjugate_image_submodule.submodule_predicate_via_naturals t := adjugate_det_eq_t hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (teichmuller_ring p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.adjugate_image_submodule)
    have hS' : q_expansion_convergence A (main_formula c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ analytic_at_zero).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.adjugate_swap hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := q_expansion_convergence.unique_2 (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold mv_power_series_coeff_at_pair
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ l, (fun k => (mv_power_series_coeff_at_pair S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := height_bound_bilinear ψ.adjugate_image_submodule (adjugate_det_eq_t hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := bilinear_combination_via_span β
    (fun x : {ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} => mv_power_series_coeff_at_pair S x.1) (fun x k => height_bound_bilinear x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : subgroup_type p → Fin _ → Fin _ → teichmuller_ring p :=
    fun ψ => if h : ψ.submodule_predicate_via_naturals t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * mv_power_series_coeff_at_pair S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have h_pos_expr : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (mv_power_series_coeff_at_pair S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : teichmuller_ring p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : subgroup_type p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have quadratic_form_real_part_nonnegativity : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_det_eq_t_2 : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = zeta_norm_bounds ψ k τ := by
    intro ψ hψ k τ
    have h1 := (has_sum_bilinear_qparam_left hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (mv_power_series_coeff_at_pair S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [h_pos_expr ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((det_eq_t_implies ψ hψ k).2 τ))
  have h_det_condition : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = zeta_norm_bounds ψ.adjugate_image_submodule l τ := by
    intro ψ hψ l τ
    have h1 := (has_sum_bilinear_qparam_right hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (mv_power_series_coeff_at_pair S ψ.adjugate_image_submodule l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, h_pos_expr ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((det_eq_t_implies _ (adjugate_det_eq_t hψ) l).2 τ))
  have det_t_quaternion : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => zeta_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_bilinear_qparam_right hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← h_det_eq_t_2 ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have h_det_eq_t : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => zeta_norm_bounds ψ.adjugate_image_submodule l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_bilinear_qparam_left hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← h_det_condition ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have box_extension_bound : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ → R ψ τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (nat_pair_equiv_finsupp_fin_two.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * zeta_norm_bounds ψ k τ₂)) (fun k => by
        have h0 := ((det_eq_t_implies ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, nat_pair_equiv_finsupp_formula, mv_power_series_coeff_at_pair, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (det_t_quaternion ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have boolean_component_weight := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [boolean_component_weight]
    ring
  have h_half_dim : ∀ ψ : subgroup_type p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (mdiff_sum_of_matrix fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (mdiff_sum_of_matrix fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨zeta_norm_bounds, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, det_t_quaternion ψ hψ, h_det_eq_t ψ hψ,
    H.E_equals_R_eventually hψ (h_half_dim ψ).1 (h_half_dim ψ).2 (box_extension_bound ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ quadratic_form_real_part_nonnegativity _

theorem good_coefficient_system.p_adelic_kernel_decomposition (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → teichmuller_ring p) (n : ℕ)
      (m : subgroup_type p → Fin r → Fin r → teichmuller_ring p) (R : subgroup_type p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, qparam_expansion_property p A (b i) fun k => β i k) ∧
      (∀ (ψ : subgroup_type p) τ₁ τ₂, ψ.submodule_predicate_via_naturals t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
        R ψ τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨zeta_norm_bounds, S, K, r, e, n, m, R, hn, h⟩ := H.p_adelic_form_expansion_existence hF hp ht hA
  refine ⟨r, fun i => zeta_norm_bounds (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end modular_forms_core.E
