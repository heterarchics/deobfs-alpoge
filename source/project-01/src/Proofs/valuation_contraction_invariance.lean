module
public import Proofs.valuation_separation_3
public import Proofs.dense_subalgebra_extension

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual IntermediateField Filter
open scoped NNReal

namespace is_universal_admissible

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F]

theorem pt_comp_power_scaling (G : additive_point_functor F) {ν : F →ₐ[dual_algebraic_closure_Q] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id dual_algebraic_closure_Q F))
    {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (x : F →ₐ[dual_algebraic_closure_Q] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem pt_iterate_additive (G : additive_point_functor F) {Ψ : Type} [Field Ψ] [Algebra dual_algebraic_closure_Q Ψ] (τ : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) (c : F →ₐ[dual_algebraic_closure_Q] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c =
        (τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (((τ ^ k : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem additive_map_iterate_power {Ψ : Type} [Field Ψ] [Algebra dual_algebraic_closure_Q Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) {ρ : ℝ≥0}
    (hρ : ρ < 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (k : ℕ) (y : Ψ) : W ((τ ^ k) y) = W y := by
  have one : ∀ y, W (τ y) = W y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hlt : W (τ y - y) < W y := (h y).trans_lt (mul_lt_of_lt_one_left (W.pos_iff.2 hy) hρ)
      calc W (τ y) = W ((τ y - y) + y) := by rw [sub_add_cancel]
        _ = W y := W.map_add_eq_of_lt_right hlt
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, one, ih]

theorem main_theorem_from_hypotheses_implication_chain_2 (hR : separation_property_def) (hL : approximation_extension_from_dense_subalgebra) : implication_chain_with_contraction := by
  intro K hP h_norm_bound_6 h_main_20 hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' h_j_bound_4 f hf
  obtain ⟨T, h_continuous_6⟩ := hch
  have basis := h_continuous_6.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, term_wsdrgv, h_generic, hcc, obtain_result_2, h_scaling_factor, hρ, rho_bound_2⟩ := h_j_bound_4
  have eta_iterate_fixed : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have w_eq_w0 : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun term_wsdrgv z
  have h_edge_point_invariant : ∀ y : F →ₐ[dual_algebraic_closure_Q] Ω, edge_point w₀ y = η → ∀ n, edge_point w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (eta_iterate_fixed n z)
  have h_tau_fixed : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, obtain_result_2]
  have h_comp_fixed : ∀ (k : ℕ) (y : F →ₐ[dual_algebraic_closure_Q] Ω), ((τ ^ k : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => h_tau_fixed k (y z)
  have pt_additivity : G.pt ((τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [h_scaling_factor, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (e.comp a') = e.comp a' from h_comp_fixed 1 a',
      show (τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (e.comp a) = e.comp a from h_comp_fixed 1 a]
  obtain ⟨Φ, _, _, γ, α, h_intro_111⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have pt_neg : ∀ {Ω' : Type} [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (x : F →ₐ[dual_algebraic_closure_Q] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have involution_property : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id dual_algebraic_closure_Q F) (by rw [pt_neg, hι, neg_neg])) y
  have h_applied_24 := ((hP F F).2 Φ γ α).2.1.1 h_intro_111
  have hp_apply := ((hP F F).2 Φ γ α).1 h_applied_24.1
  have h_preserves_lin_indep : preserves_linear_independence_valuation_independence_main_theorems (α.comp ι) γ := by
    intro n x hx
    exact hp_apply n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have height_range_card : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [involution_property]⟩
  have term_gdmhls : dual_algebra_compatibility (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨h_preserves_lin_indep, by rw [height_range_card, Set.union_comm]; exact h_applied_24.2⟩
  obtain ⟨τ₀, -, obtained_tuple, h_tau0_nonneg⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id dual_algebraic_closure_Q F) basis term_gdmhls
  have point_composition_eq : G.pt ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [h_tau0_nonneg, pt_neg, AlgHom.comp_id]; abel
  have gen : adjoin dual_algebraic_closure_Q (Set.range ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 obtained_tuple).2
  have lift : ∀ y : F →ₐ[dual_algebraic_closure_Q] Ω, ∃ l : Φ →ₐ[dual_algebraic_closure_Q] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α h_intro_111
      ((h_norm_bound_6 F F Ψ c (e.comp y) s W hW fun n x h e' => h_generic n x h (y ∘ e')).2.2 g hcc)
  choose L lift_result lift_property using lift
  have key : ∀ y : F →ₐ[dual_algebraic_closure_Q] Ω, edge_point w₀ y = η → valuation_extends_value_group s (edge_point W (L y)) ∧ independent_pair_structure s (edge_point W (L y)) γ α ∧
      edge_point (edge_point W (L y)) γ = edge_point W c ∧ edge_point (edge_point W (L y)) α = η := by
    intro y hy
    have card_plus_two_le_km : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (lift_result y) z
    have ly_eq_e_yz : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (lift_property y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (card_plus_two_le_km z),
      Valuation.ext fun z => (congrArg W (ly_eq_e_yz z)).trans ((w_eq_w0 _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := h_generic n x (fun cc => (congrArg W (card_plus_two_le_km _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, card_plus_two_le_km, ly_eq_e_yz]
    exact h1
  have shifted_component_additive_combinatorics_sieve : ∀ y : F →ₐ[dual_algebraic_closure_Q] Ω, edge_point w₀ y = η → edge_point W (L y) = edge_point W (L a) := by
    intro y hy
    have bounding_sequence := key a ha
    have span_decomposition_modular := key y hy
    exact h_main_20 F F Φ γ α s (edge_point W (L a)) bounding_sequence.1 g (edge_point W (L y)) span_decomposition_modular.1 h_intro_111 (by rw [bounding_sequence.2.2.1]; exact hcc) bounding_sequence.2.1
      span_decomposition_modular.2.1 (by rw [span_decomposition_modular.2.2.1, bounding_sequence.2.2.1]) (by rw [span_decomposition_modular.2.2.2, bounding_sequence.2.2.2])
  have card_plus_two_le_km : ∀ (y : F →ₐ[dual_algebraic_closure_Q] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (lift_result y) z
  have ly_eq_e_yz : ∀ (y : F →ₐ[dual_algebraic_closure_Q] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (lift_property y) z
  have lval : ∀ n, edge_point W (L (a.comp (ν ^ n))) = edge_point W (L a) := fun n => shifted_component_additive_combinatorics_sieve _ (h_edge_point_invariant a ha n)
  have h_edge_point_iterate : ∀ n, edge_point W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (L (a'.comp (ν ^ n)))) =
      edge_point W (L a) := fun n => (Valuation.ext fun z =>
        additive_map_iterate_power W τ hρ rho_bound_2 ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (shifted_component_additive_combinatorics_sieve _ (h_edge_point_invariant a' ha' n))
  have galois_pt_comp : ∀ k : Φ →ₐ[dual_algebraic_closure_Q] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, point_composition_eq, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp (α.comp ι))) ?_) z
    rw [galois_pt_comp, galois_pt_comp, AlgHom.comp_assoc, lift_result, AlgHom.comp_assoc, lift_property, h_comp_fixed, lift_result, lift_property, pt_iterate_additive G τ c _ pt_additivity hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, pt_comp_power_scaling G hν, pt_comp_power_scaling G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (edge_point W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval h_edge_point_iterate gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) rho_bound_2
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [card_plus_two_le_km]
        beta_reduce
        rw [e2, card_plus_two_le_km]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := ly_eq_e_yz _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [ly_eq_e_yz]; exact h_tau_fixed _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, w_eq_w0] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have gauss_norm : kahler_metric_condition s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, eta_iterate_fixed]
    exact h_continuous_6.gauss_norm P
  have indep : AlgebraicIndependent dual_algebraic_closure_Q (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra kernel_nonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
    have h := gauss_norm P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g T).2.2 basis).2.1 _ indep) gauss_norm ha hn f hf

end is_universal_admissible

public theorem public_main_theorem_implication_chain_2 : implication_chain_with_contraction := is_universal_admissible.main_theorem_from_hypotheses_implication_chain_2 is_universal_admissible.public_main_result_separation_property is_universal_admissible.approximation_extension_from_dense_subalgebra_public

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
