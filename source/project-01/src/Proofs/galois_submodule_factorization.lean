import Proofs.padic_embedding_uniqueness
import Proofs.abelian_variety_realizability
import Proofs.valuation_norm_equivalences

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField Matrix

variable {K : field_structure_def} [NumberField K] {n : ℕ}

theorem submodule_span_k_rational_points {p : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {v : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : ∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ i, γ.1 (v i) = v i) {M : Submodule (padic_integral_closure ι) (Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic)}
    (hM : ∀ γ : stabilizer_of_intermediate_field K, γ.1 ∘ v ∈ M) : v ∈ Submodule.span (padic_integral_closure ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := axiom_bundle.main_rank_bound.is_galois_extension_galois_ring_of_integers K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic) (y : 𝓞 L) : τ y ∈ padic_integral_closure ι := galois_stabilizer_arithmetic.padic_norm_roots_of_unity.norm_embedding_le_one (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z => ι.injective (RingHom.congr_fun (padic_embedding_uniqueness_matrix_quadratic_forms_2 (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y => (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := galois_stabilizer_arithmetic.padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).eqLocusField
      (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic)).toIntermediateField fun a : K => γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic)) : ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (padic_integral_closure ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal algebraic_closure_Q_galois_stabilizer_arithmetic) (AlgHom.normal_bijective K algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i => (τ.liftNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : algebraic_closure_Q_galois_stabilizer_arithmetic) • (_ : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul, zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : algebraic_closure_Q_galois_stabilizer_arithmetic) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by rw [padic_integral_closure_membership, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem existence_of_matrix_factorization_with_ring_membership {w : rule_entry K} (E : padic_data w) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {T : Type} {v : T → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (int : ∀ t i, v t i ∈ padic_integral_closure E.e) (E_element_sum_zero : ∀ (γ : stabilizer_of_intermediate_field K) t, ∃ t', γ.1 ∘ v t = v t')
    (fixed : ∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) algebraic_closure_Q_galois_stabilizer_arithmetic) (B : Matrix (Fin n) (Fin m) algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ padic_integral_closure E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (padic_integral_closure E.e).toSubring.map e) → ∀ l, c l ∈ (padic_integral_closure E.e).toSubring.map e := by
  have val {a : K} : a ∈ germ_image_set w ↔ (a : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ padic_integral_closure E.e := axiom_bundle.valuation_integrality_spectral.valuation_span_power_bound_generic_point_valuation ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (padic_integral_closure E.e) (Set.range v)
  let M : Submodule (germ_image_set w) (Fin n → germ_image_set w) :=
    { carrier := {u | (fun i => ((u i : K) : algebraic_closure_Q_galois_stabilizer_arithmetic)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing (germ_image_set w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := submodule_span_k_rational_points (M := N) (fun γ q => fixed γ q t) fun γ =>
      (E_element_sum_zero γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ => LinearMap.range (Algebra.linearMap (padic_integral_closure E.e) algebraic_closure_Q_galois_stabilizer_arithmetic) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M := ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) => r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : algebraic_closure_Q_galois_stabilizer_arithmetic) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : algebraic_closure_Q_galois_stabilizer_arithmetic)) (b.sum_repr u')).symm.trans ?_
        generalize b.repr u' = c
        simp [B, mulVec, dotProduct, mul_comm],
        mulVec_mulVec _ A, hf, one_mulVec]
      exact ⟨rfl, fun l => val.1 (Subtype.mem _)⟩
    | zero => simp
    | add _ _ _ _ p q => exact ⟨by rw [mulVec_add, mulVec_add, p.1, q.1], fun l => by
        rw [mulVec_add]
        exact add_mem (p.2 l) (q.2 l)⟩
    | smul a _ _ p => exact ⟨by rw [mulVec_smul, mulVec_smul, p.1], fun l => by
        rw [mulVec_smul]
        exact mul_mem a.2 (p.2 l)⟩
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (padic_integral_closure E.e).toSubring.map e := by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun t r => r ▸ h t
    | zero => simp [dotProduct]
    | add _ _ _ _ p q => simpa [mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib, -Subring.mem_map] using add_mem p q
    | smul a u _ p =>
      rw [mulVec_smul, show e ∘ (a • A *ᵥ u) = e a • e ∘ (A *ᵥ u) from funext fun _ => map_mul e _ _, dotProduct_smul]
      exact mul_mem ⟨a, a.2, rfl⟩ p
  have := all (B *ᵥ Pi.single l 1) (mulVec_single_one B l ▸ (b l).2)
  rw [mulVec_mulVec, hf, one_mulVec] at this
  simpa [dotProduct, Pi.single_apply, apply_ite e, -Subring.mem_map] using this

end matrix_quadratic_forms_2
