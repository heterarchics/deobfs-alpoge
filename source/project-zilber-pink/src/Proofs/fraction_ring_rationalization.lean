import Proofs.char_hom_extension_radical
import Proofs.abelian_scheme_isogeny

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 4
set_option pp.maxSteps 150
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open MvPolynomial W.weighted_homogeneous_constructions smoothness_elimination_density.A Filter Topology
open W (Int)

theorem adjoint_matrix_factorization {S A : Type} [CommRing S] [IsDomain S] [CharZero S] [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A]
    [Algebra.IsIntegral S A] (K L : Type) [Field K] [Field L] [Algebra S K] [IsFractionRing S K] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra S L] [IsScalarTower S K L] [IsScalarTower S A L] [FiniteDimensional K L] : ∃ ρ : S, ρ ≠ 0 ∧ ∀ ψ : A →+* ℂ,
      ψ (algebraMap S A ρ) ≠ 0 → (∀ ψ' : A →+* ℂ, (∀ x, ψ' (algebraMap S A x) = ψ (algebraMap S A x)) → ψ' = ψ) →
        ∀ f, ∃ p q : S, q ≠ 0 ∧ f * algebraMap S A q = algebraMap S A p := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective S K)
  have it : ∀ a : A, IsIntegral S (algebraMap A L a) := fun a => (Algebra.IsIntegral.isIntegral (R := S) a).algebraMap
  let Ω := AlgebraicClosure L
  let em : (L →ₐ[K] Ω) → A →ₐ[S] integralClosure S Ω := fun σ => ((σ.restrictScalars S).comp (IsScalarTower.toAlgHom S A L)).codRestrict
    _ fun a => (it a).map (σ.restrictScalars S)
  let σ₁ := IsScalarTower.toAlgHom K L Ω
  have : ∀ σ, ∃ a, σ ≠ σ₁ → em σ a - em σ₁ a ≠ 0 := fun σ => by
    by_contra! h
    exact (h 0).1 (AlgHom.coe_ringHom_injective (IsFractionRing.ringHom_ext (A := A) fun a =>
      congrArg Subtype.val (sub_eq_zero.1 (h a).2)))
  choose g hg using this
  refine ((Algebra.IsIntegral.isIntegral (R := S) _).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.2 fun σ (m : σ ∈ Finset.univ.erase σ₁) => hg σ (Finset.ne_of_mem_erase m)))).imp fun ρ =>
      And.imp_right fun ⟨u, hu⟩ ψ h k f => ?_
  letI := (em σ₁).toRingHom.toAlgebra
  haveI : IsScalarTower S A (integralClosure S Ω) := .of_algebraMap_eq fun x => ((em σ₁).commutes x).symm
  obtain ⟨Ψ, hΨ⟩ := lo (algebraMap A (integralClosure S Ω)) (fun b => (Algebra.IsIntegral.isIntegral (R := S) b).tower_top) ψ
    fun a z => by rw [IsFractionRing.to_map_eq_zero_iff.1 ((map_eq_zero σ₁).1 (congrArg Subtype.val z)), map_zero]
  replace hΨ : ∀ a, Ψ (em σ₁ a) = ψ a := hΨ
  rw [← hΨ, AlgHom.commutes, hu, map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at h
  have pr := (Field.primitive_element_iff_algHom_eq_of_eval K Ω (fun _ => IsAlgClosed.splits _) 0 σ₁).2
    fun σ _ => by_contra fun ne => h.1 σ (Finset.mem_erase.2 ⟨Ne.symm ne, Finset.mem_univ _⟩) (by
      rw [map_sub, hΨ, ← k (Ψ.comp (em σ).toRingHom) fun x => (congrArg Ψ (((em σ).commutes x).trans
        ((em σ₁).commutes x).symm)).trans (hΨ _)]
      exact sub_self _)
  rw [IntermediateField.adjoin_zero] at pr
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (pr.ge (IntermediateField.mem_top (x := algebraMap A L f)))
  obtain ⟨⟨p, q⟩, e⟩ := IsLocalization.surj (nonZeroDivisors S) c
  refine ⟨p, q, nonZeroDivisors.coe_ne_zero q, IsFractionRing.injective A L ?_⟩
  rw [map_mul, ← hc, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S K L,
    IsScalarTower.algebraMap_apply S K L, ← map_mul, e]

attribute [local instance] FractionRing.liftAlgebra in
theorem finite_module_rationalization (S A : Type) [CommRing S] [IsDomain S] [CharZero S] [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A]
    [Module.Finite S A] : ∃ ρ : S, ρ ≠ 0 ∧ ∀ ψ : A →+* ℂ, ψ (algebraMap S A ρ) ≠ 0 →
      (∀ ψ' : A →+* ℂ, (∀ x, ψ' (algebraMap S A x) = ψ (algebraMap S A x)) → ψ' = ψ) →
        ∀ f, ∃ p q : S, q ≠ 0 ∧ f * algebraMap S A q = algebraMap S A p := adjoint_matrix_factorization (FractionRing S) (FractionRing A)

variable {A σ κ : Type} [Fintype σ] [Fintype κ] {Y : Set A} {w : σ → ℕ} {u : A → σ → ℂ} {ι : κ → σ} {e Δ n k : ℕ}
  {h : MvPolynomial κ ℂ} {z : A → κ → ℂ} {a : A → ℂ} {y : A}

omit [Fintype σ] [Fintype κ] in
theorem eval_rename_weight_one (hw : ∀ i, w (ι i) = 1) (P : MvPolynomial κ ℂ) : span_membership_set Y w u (rename ι P) = span_membership_set Y 1 (u · ∘ ι) P := by
  rw [span_membership_set, span_membership_set, aeval_rename]
  congr 2
  funext i y
  simp [hw]

omit [Fintype σ] in
theorem rank_in_subset [IsDomain (PerfectoidData Y w u)] (hw : ∀ i, w (ι i) = 1) (hd : filtered_ring_structure_witt_verschiebung_filtration Y 1 (u · ∘ ι) e Δ)
    (all : ∀ T, compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u (X (ι i)) ∈ T) → ∀ x, x ∈ T) (q : Fin (e + 1 + 1) → MvPolynomial σ ℂ) :
    ∃ R : MvPolynomial (Fin (e + 1 + 1)) ℂ, R ≠ 0 ∧ approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u (aeval q R) = 0 := by
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u (X (ι i))) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, f_i_nonzero, f1, -, f2⟩ := floor_log_theta_inverse_over_f hd 1 (fun o => o.elim (X i) (p_lifts_to_ring M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (determinant_weighted_homogeneous 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    have := alg_hom_aeval_option_commute ((approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u).comp (rename ι)) (height_ratio_of_proportional.2 ((eval_rename_weight_one hw _).trans f2))
    simp only [map_ex_commutes_with, AlgHom.comp_apply, rename_X] at this
    exact ⟨F, f_i_nonzero, f1, this⟩) Finset.univ
  by_contra! c
  have i := (algebraicIndependent_iff.2 fun R z => by_contra fun o => c R o ((comp_aeval_apply q _ R).trans z)).cardinalMk_le_trdeg
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range (p_lifts_to_ring M fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u (X (ι i))))) (PerfectoidData Y w u) :=
    ⟨fun x => (integrally_closed_implies_integral _ (fun T t s => all T t fun i => m T t s i (Finset.mem_univ i)) _
      (fun j => ⟨⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩) x).isAlgebraic⟩
  rw [← (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ (p_lifts_to_ring M fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u (X (ι i)))
    ((Cardinal.mk_le_of_injective (Fin.succ_injective _)).trans i)).cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin,
    Nat.cast_le] at i
  omega

theorem none_variable_rationalization {u : A → Option κ → ℂ} [IsDomain (PerfectoidData Y (option_degree_weight k) u)] (all : ∀ T, compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (m : y ∈ Y) (h0 : eval (u y ∘ some) h ≠ 0) (relation_B_unique : ∀ x ∈ differential_matrix_data Y (option_degree_weight k) u, ∀ x' ∈ polynomial_closure Y (option_degree_weight k) u, eval (x ∘ some) h ≠ 0 →
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some Q) ≠ 0 ∧
        approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (X none) * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some Q) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u := ⟨_, rfl⟩
  have trace_zero_sl2_subalgebra : Function.Surjective Φ.toRingHom := hΦ ▸ weighted_eval_alg_hom_surjective
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ differential_matrix_data Y (option_degree_weight k) u, eval x P = 0 := fun P => hΦ ▸ cayley_transform_equation
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (PerfectoidData Y (option_degree_weight k) u) := ⟨integrally_closed_implies_integral _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (PerfectoidData Y (option_degree_weight k) u) := .of_surjective Φ trace_zero_sl2_subalgebra
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (PerfectoidData Y (option_degree_weight k) u)
  haveI : Module.Finite S (PerfectoidData Y (option_degree_weight k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, height_zero_real, H⟩ := finite_module_rationalization S (PerfectoidData Y (option_degree_weight k) u)
  obtain ⟨x, x1, c0_prime_bound⟩ : ∃ x ∈ differential_matrix_data Y (option_degree_weight k) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! c
    refine mul_ne_zero (fun z => height_zero_real (Subtype.ext z)) (fun z => h0 ?_) ((map_mul Φ _ _).symm.trans ((pi _).2 c))
    simpa [eval_rename] using (pi _).1 z _ ⟨y, m, 1, rfl⟩
  rw [map_mul, mul_ne_zero_iff] at c0_prime_bound
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PerfectoidData Y (option_degree_weight k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective trace_zero_sl2_subalgebra
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne c0_prime_bound.1) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have g_inverse_lipschitz : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := relation_B_unique x x1 (fun o => ψ' (Φ (X o))) (fun P z => by rw [← g_inverse_lipschitz, (pi P).2 z, map_zero])
      (by rw [← eval_rename]; exact c0_prime_bound.2) (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (trace_zero_sl2_subalgebra.forall.2 fun P => (g_inverse_lipschitz P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩

theorem coeff_is_integral {u : A → Option κ → ℂ} [IsDomain (PerfectoidData Y (option_degree_weight k) u)] (all : ∀ T, compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (m : y ∈ Y) (h0 : eval (u y ∘ some) h ≠ 0) (relation_B_unique : ∀ x ∈ differential_matrix_data Y (option_degree_weight k) u, ∀ x' ∈ polynomial_closure Y (option_degree_weight k) u, eval (x ∘ some) h ≠ 0 →
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := none_variable_rationalization all m h0 relation_B_unique
  have fin_n_vector := eval_rename_weight_one (Y := Y) (w := option_degree_weight k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, height_ratio_of_proportional, map_sub, map_mul, sub_eq_zero, fin_n_vector, fin_n_vector] at e
  rw [Ne, height_ratio_of_proportional, fin_n_vector] at q0
  obtain ⟨i, -, y, hy⟩ := exists_bounded_degree_nonzero_coeff Y 1 (u · ∘ some) Q q0
  rw [co_set_is_cone] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, aeval_homogeneous_X_substitution Y (option_degree_weight k) u (j := k) (isWeightedHomogeneous_X ℂ (option_degree_weight k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, co_set_is_cone, co_set_is_cone] at this

variable [TopologicalSpace A]
variable (w u) in
def analytic_path_structure (p : ℂ × A) (o : σ) : ℂ := p.1 ^ w o * u p.2 o
variable (Y w u ι h n) in
def e7_structure : Prop := ∀ ε > 0, ∃ K ⊆ Y, IsCompact K ∧ ∀ y ∈ Y, ε * ‖u y ∘ ι‖ ^ n ≤ ‖eval (u y ∘ ι) h‖ → ∃ y' ∈ K, ∃ s, u y = analytic_path_structure w u (s, y')
variable (Y u ι) in
structure matrix_inverse_data (y : A) (π : (Fin e → ℂ) → A) : Prop where
  zero : π 0 = y
  mem : ∀ᶠ v in 𝓝 0, π v ∈ Y
  analytic : ∀ o, AnalyticAt ℂ (fun v => u (π v) o) 0
  derivative_injectivity : ∀ s : ℂ, s ≠ 0 → Function.Injective (fderiv ℂ (fun v : Fin (e + 1) → ℂ => (s + v 0) • (u (π (Fin.tail v)) ∘ ι)) 0)

omit [Fintype σ] in
theorem continuous_on_product (wronskian_growth_bound : ContinuousOn u Y) : ContinuousOn (analytic_path_structure w u) (Set.univ ×ˢ Y) := continuousOn_pi.2 fun o =>
  (continuousOn_fst.pow _).mul ((continuousOn_pi.1 wronskian_growth_bound o).comp continuousOn_snd fun _ m => m.2)
omit [TopologicalSpace A] in
theorem matrix_inverse_data.real_to_complex {π : (Fin e → ℂ) → A} (c : matrix_inverse_data Y u ι y π) (s : ℂ) :
    AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => analytic_path_structure w u (s + v 0, π (Fin.tail v))) 0 ∧
      ∀ᶠ v : Fin (e + 1) → ℂ in 𝓝 0, analytic_path_structure w u (s + v 0, π (Fin.tail v)) ∈ differential_matrix_data Y w u := by
  have p := fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (e + 1) => ℂ) i).analyticAt 0
  have t : AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => Fin.tail v) 0 := .pi fun i => p i.succ
  exact ⟨.pi fun o => ((analyticAt_const.add (p 0)).pow _).mul ((c.analytic o).comp_of_eq t rfl :),
    (t.continuousAt.eventually c.mem).mono fun v m => ⟨_, m, _, rfl⟩⟩

variable (hw : ∀ i, w (ι i) = 1) (wronskian_growth_bound : ContinuousOn u Y) (nz : ∀ y ∈ Y, u y ∘ ι ≠ 0) (hh : h.IsHomogeneous n) (pr : e7_structure Y w u ι n h)
include hw
omit [Fintype σ] [Fintype κ] [TopologicalSpace A] in
theorem composition_with_inclusion (s : ℂ) (y : A) : analytic_path_structure w u (s, y) ∘ ι = s • (u y ∘ ι) := funext fun i => by simp [analytic_path_structure, hw]
include wronskian_growth_bound nz hh pr
theorem annihilator_is_zero {x : σ → ℂ} (h0 : eval (x ∘ ι) h ≠ 0) : ∃ C ⊆ Set.univ ×ˢ Y, IsCompact C ∧ ∀ᶠ x' in 𝓝 x, x' ∈ differential_matrix_data Y w u → x' ∈ analytic_path_structure w u '' C := by
  have ci : Continuous fun x : σ → ℂ => x ∘ ι := continuous_pi fun i => continuous_apply _
  obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt (norm_pos_iff.2 h0) (‖x ∘ ι‖ ^ n)
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := pr ε e0
  obtain ⟨η, eta_pos, pair_four_eq_neg_2⟩ := matrix_left_inverse.exists_forall_le' (ci.norm.comp_continuousOn (wronskian_growth_bound.mono matrix_right_inverse)) fun y m => norm_pos_iff.2 (nz y (matrix_right_inverse m))
  refine ⟨_, Set.prod_mono (Set.subset_univ _) matrix_right_inverse, (isCompact_closedBall 0 ((‖x ∘ ι‖ + 1) / η)).prod matrix_left_inverse, ?_⟩
  filter_upwards [((ci.norm.pow n).mul continuous_const).continuousAt.eventually_lt
    ((continuous_eval h).comp ci).norm.continuousAt e1, ci.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)]
  rintro _ a b ⟨y, m, s, rfl⟩
  replace a : ‖analytic_path_structure w u (s, y) ∘ ι‖ ^ n * ε < ‖eval (analytic_path_structure w u (s, y) ∘ ι) h‖ := a
  rw [composition_with_inclusion hw, show eval (s • _) h = s ^ n * eval _ h from W.scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) hh _ _, norm_smul, norm_mul, norm_pow, mul_pow,
    mul_assoc] at a
  obtain ⟨y', m', s', q⟩ := unit_shift_lemma y m ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left a (by positivity)).le)
  have e : analytic_path_structure w u (s * s', y') = analytic_path_structure w u (s, y) := funext fun o => by simp only [analytic_path_structure, q, mul_pow, mul_assoc]
  replace b : ‖analytic_path_structure w u (s, y) ∘ ι‖ < _ := b
  rw [← e, composition_with_inclusion hw, norm_smul] at b
  exact ⟨_, ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ eta_pos).2 ((mul_le_mul_of_nonneg_left (pair_four_eq_neg_2 _ m') (norm_nonneg _)).trans b.le)), m'⟩, e⟩

theorem local_data_update (fl : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) [IsDomain (PerfectoidData Y w u)] (n0 : n ≠ 0) (hd : filtered_ring_structure_witt_verschiebung_filtration Y 1 (u · ∘ ι) e Δ)
    (all : ∀ T, compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u (X (ι i)) ∈ T) → ∀ x, x ∈ T) (ch : ∀ y ∈ Y, ∃ π : (Fin e → ℂ) → A, matrix_inverse_data Y u ι y π) :
    ∀ x ∈ polynomial_closure Y w u, eval (x ∘ ι) h ≠ 0 → x ∈ differential_matrix_data Y w u := fun x m h0 => by
  refine fl σ (RingHom.ker (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y w u)) (rename ι h) (e + 1) (differential_matrix_data Y w u) (RingHom.ker_isPrime _) (Ideal.ext fun P => cayley_transform_equation.symm)
    (rank_in_subset hw hd all) (fun x m h0 => ?_) ?_ x (fun P z => m P (cayley_transform_equation.1 z)) (by rwa [eval_rename])
  · obtain ⟨C, c1, c2, abs_le_one_cases⟩ := annihilator_is_zero hw wronskian_growth_bound nz hh pr (x := x) (by rwa [eval_rename] at h0)
    obtain ⟨p, q, rfl⟩ := (c2.image_of_continuousOn ((continuous_on_product wronskian_growth_bound).mono c1)).isClosed.closure_subset
      (mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 m).mp abs_le_one_cases))
    exact ⟨_, (c1 q).2, _, rfl⟩
  rintro _ ⟨y, m, s, rfl⟩ h0
  obtain ⟨π, c⟩ := ch y m
  obtain ⟨a1, a2⟩ := c.real_to_complex (w := w) s
  obtain ⟨r, height_zero_real, hr⟩ := Metric.eventually_nhds_iff_ball.1 (a1.eventually_analyticAt.and a2)
  refine ⟨_, r, height_zero_real, show _ = analytic_path_structure w u (s, y) from congrArg (analytic_path_structure w u) (Prod.ext (add_zero s) c.zero),
    fun v q => (hr v q).1.differentiableAt.differentiableWithinAt,
    fun v v' q => c.derivative_injectivity s (fun z => h0 ?_) ?_, fun v q => (hr v q).2⟩
  · show eval (analytic_path_structure w u (s, y)) _ = 0
    rw [eval_rename, composition_with_inclusion hw]
    refine (W.scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) hh s (u y ∘ ι)).trans ?_
    rw [z, zero_pow n0, zero_mul]
  · have d := (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi'.1 a1.differentiableAt.hasFDerivAt (ι i)).congr_of_eventuallyEq
      (f₁ := fun v => (s + v 0) • (u (π (Fin.tail v)) ∘ ι)) (.of_forall fun v => (composition_with_inclusion hw (s + v 0) (π (Fin.tail v))).symm)
    rw [d.fderiv]
    exact funext fun i => congrFun q (ι i)

omit hw wronskian_growth_bound nz hh pr in
theorem local_analytic_parametrization_near_nonzero {π : (Fin e → ℂ) → A} (wronskian_growth_bound : ContinuousOn z Y) (nz : ∀ y ∈ Y, z y ≠ 0) (hh : h.IsHomogeneous n) (pr : e7_structure Y 1 z id n h)
    (proper_subgroup_existence : ∀ x ∈ polynomial_closure Y 1 z, eval x h ≠ 0 → x ∈ differential_matrix_data Y 1 z) (m : y ∈ Y) (h0 : eval (z y) h ≠ 0) (c : matrix_inverse_data Y z id y π)
    (lc : ∀ y₁ ∈ Y, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (z y₁) (z y) → ∃ γ : A → Fin e → ℂ, Tendsto γ (𝓝[Y] y₁) (𝓝 0) ∧ ∀ x ∈ Y, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (z x) (z (π (γ x)))) :
    ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ, AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      map Φ (𝓝 0) = 𝓝[polynomial_closure Y 1 z] z y := by
  have exp_decay_factor : ∀ p, analytic_path_structure 1 z p = p.1 • z p.2 := fun p => composition_with_inclusion (ι := id) (fun _ => rfl) p.1 p.2
  obtain ⟨a1, a2⟩ := c.real_to_complex (w := 1) 1
  simp only [exp_decay_factor] at a1 a2
  have e0 : (1 + (0 : Fin (e + 1) → ℂ) 0) • z (π (Fin.tail (0 : Fin (e + 1) → ℂ))) = z y := by
    rw [Pi.zero_apply, add_zero, one_smul]; exact congrArg z c.zero
  refine ⟨_, a1, e0, nz y m, c.derivative_injectivity 1 one_ne_zero, le_antisymm (tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e0).le, a2.mono fun v q P r => r _ q⟩) fun O o => ?_⟩
  replace o : ∀ᶠ v : Fin (e + 1) → ℂ in 𝓝 0, (1 + v 0) • z (π (Fin.tail v)) ∈ O := o
  obtain ⟨C, c1, c2, abs_le_one_cases⟩ := annihilator_is_zero (ι := id) (w := 1) (u := z) (x := z y) (fun _ => rfl) wronskian_growth_bound nz hh pr h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz y m)
  replace hi : z y i ≠ 0 := hi
  have k := c2.eventually_forall_of_forall_eventually (x₀ := z y) (P := fun x p => p ∈ Set.univ ×ˢ Y → analytic_path_structure 1 z p = x → x ∈ O) fun p q => by
    have matrix_entry_bound_conjTranspose := (continuous_on_product (w := 1) wronskian_growth_bound p (c1 q)).tendsto
    have snoc_extend := (continuousAt_snd (p := (z y, p))).tendsto
    by_cases r : analytic_path_structure 1 z p = z y
    · obtain ⟨γ, g1, g2⟩ := lc _ (c1 q).2 ⟨p.1, fun s => nz y m (by rw [← r, exp_decay_factor, s, zero_smul]), r.symm.trans (exp_decay_factor p)⟩
      have t1 : Tendsto (fun p : ℂ × A => γ p.2) (𝓝[Set.univ ×ˢ Y] p) (𝓝 0) :=
        g1.comp (continuousWithinAt_snd.tendsto_nhdsWithin fun _ m => m.2)
      have t2 : Tendsto (fun p : ℂ × A => z (π (γ p.2)) i) (𝓝[Set.univ ×ˢ Y] p) (𝓝 (z y i)) :=
        ((c.analytic i).continuousAt.tendsto.comp t1).mono_right (congrArg (fun x => 𝓝 (z x i)) c.zero).le
      have sum_bounded_by_next_growth : Tendsto (fun p : ℂ × A => (Fin.cons (analytic_path_structure 1 z p i / z (π (γ p.2)) i - 1) (γ p.2) : Fin (e + 1) → ℂ))
          (𝓝[Set.univ ×ˢ Y] p) (𝓝 0) := tendsto_pi_nhds.2 fun j => by
        refine Fin.cases ?_ (fun j => tendsto_pi_nhds.1 t1 j) j
        have := ((tendsto_pi_nhds.1 matrix_entry_bound_conjTranspose i).div t2 hi).sub_const 1
        rw [r, div_self hi, sub_self] at this
        exact this
      refine (snoc_extend.eventually (eventually_nhdsWithin_iff.1 ((sum_bounded_by_next_growth.eventually o).and (t2.eventually_ne hi)))).mono fun p a b d => ?_
      obtain ⟨s, s0, f⟩ := g2 _ b.2
      obtain ⟨h1, h2⟩ := a b
      rw [Fin.cons_zero, Fin.tail_cons, add_sub_cancel, exp_decay_factor, f, smul_smul] at h1
      rw [f] at h2
      rw [← d, exp_decay_factor]
      rwa [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul h2),
        div_mul_cancel₀ _ s0] at h1
    · obtain ⟨U, V, u1, double_submodule_via_product, d⟩ := t2_separation_nhds r
      exact ((snoc_extend.eventually (eventually_nhdsWithin_iff.1 (matrix_entry_bound_conjTranspose.eventually_mem u1))).and
        ((continuousAt_fst (p := (z y, p))).tendsto.eventually_mem double_submodule_via_product)).mono
          fun p a b f => (Set.disjoint_left.1 d (a.1 b) (by rw [f]; exact a.2)).elim
  refine mem_nhdsWithin_iff_eventually.2 ?_
  filter_upwards [k, abs_le_one_cases, (continuous_eval h).continuousAt.eventually_ne h0] with x a b d q
  obtain ⟨p, r, f⟩ := b (proper_subgroup_existence x q d)
  exact a p r (c1 r) f

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
