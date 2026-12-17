import Proofs.derivations_tau_algebraicity
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.derivation_valuation_transfer.C
open Set derivation_approximation_framework Cardinal
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open reduction_valuation_roth (Over)
variable {k K M F σ τ : Type} [Field k] [Field K] [Field M] [Field F] [Algebra K M] {y t : M} {O : ValuationSubring M}
section
open Polynomial
theorem pm (o : Over K O) (m : y ∈ O) (p : K[X]) : aeval y p ∈ O := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add]; exact add_mem a b
  | monomial n a => rw [aeval_monomial]; exact mul_mem (o a) (pow_mem m n)
theorem constant_color_count (o : Over K O) {c : K} (h : c ≠ 0) : O.valuation (algebraMap K M c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (o c)) (by
  have := (O.valuation_le_one_iff _).2 (o c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 h))] at this)
theorem zeta_eval_pair (o : Over K O) (l : O.valuation y < 1) {p : K[X]} (h : p.coeff 0 = 0) : O.valuation (aeval y p) ≤ O.valuation y := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 h
  rw [map_mul, aeval_X, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pm o ((O.valuation_le_one_iff _).1 l.le) q))
theorem valuation_aeval_nonzero_const_term_eq_one (o : Over K O) (l : O.valuation y < 1) {p : K[X]} (h : p.coeff 0 ≠ 0) : O.valuation (aeval y p) = 1 := by
  have := (zeta_eval_pair o l (p := p - C (p.coeff 0)) (by simp)).trans_lt l
  rw [map_sub, aeval_C, ← constant_color_count o h] at this
  exact (Valuation.map_eq_of_sub_lt _ this).trans (constant_color_count o h)
variable (g : IntermediateField.adjoin K {y} = ⊤)
include g
theorem val (t : M) : ∃ c : K, ∀ O : ValuationSubring M, Over K O → O.valuation y < 1 → t ∈ O → O.valuation (t - algebraMap K M c) ≤ O.valuation y := by
  classical
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K t).1 (g.ge trivial)
  obtain ⟨p', q', a, b, u⟩ := extract_gcd p q
  generalize gcd p q = d at a b
  subst a b
  by_cases z : aeval y d = 0 ∨ aeval y q' = 0
  · exact ⟨0, fun O _ _ _ => by rcases z with z | z <;> simp [z]⟩
  rw [not_or] at z
  rw [map_mul, map_mul, mul_div_mul_left _ _ z.1]
  refine ⟨p'.coeff 0 / q'.coeff 0, fun O o l m => ?_⟩
  by_cases h : q'.coeff 0 = 0
  · rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 z.2),
      valuation_aeval_nonzero_const_term_eq_one o l fun h' => not_isUnit_X (isUnit_of_dvd_unit (dvd_gcd (X_dvd_iff.2 h') (X_dvd_iff.2 h)) u)] at m
    exact absurd ((zeta_eval_pair o l h).trans_lt l) m.not_gt
  have := zeta_eval_pair o l (p := p' - q' * C (p'.coeff 0 / q'.coeff 0)) (by rw [coeff_sub, coeff_mul_C, mul_div_cancel₀ _ h, sub_self])
  rwa [map_sub, map_mul, aeval_C, ← mul_div_cancel₀ (aeval y p') z.2, ← mul_sub, map_mul, valuation_aeval_nonzero_const_term_eq_one o l h, one_mul] at this
theorem teichm_ller_lift (o : Over K O) (l : O.valuation y < 1) {a : M} (h : O.valuation a < 1) : O.valuation a ≤ O.valuation y := by
  obtain ⟨c, e⟩ := val g a
  have e := e O o l ((O.valuation_le_one_iff _).1 h.le)
  by_cases z : c = 0
  · simpa [z] using e
  · exact absurd ((Valuation.map_eq_of_sub_lt _ ((e.trans_lt l).trans_eq (constant_color_count o z).symm)).trans (constant_color_count o z)) h.ne
theorem transcendental_not_in_base_field (tr : Transcendental K y) (n : t ∉ range (algebraMap K M)) : Transcendental K t := fun a => by
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_simple_iff K t).1 (g.ge trivial)
  have z : aeval y q ≠ 0 := fun z => n ⟨0, by simp [e, z]⟩
  have q0 : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.2 fun h => z (by rw [h, map_zero])
  have r := transcendental_iff.1 (tr.extendScalars (algebraicClosure K M)) (p.map (algebraMap K _) - C ⟨t, mem_algebraicClosure_iff.2 a⟩ * q.map (algebraMap K _)) (by
    rw [map_sub, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, aeval_C, sub_eq_zero]
    exact (div_mul_cancel₀ _ z).symm.trans (congrArg (· * _) e.symm))
  have s := congrArg (fun r => algebraMap _ M (coeff r q.natDegree)) (sub_eq_zero.1 r)
  simp only [coeff_C_mul, coeff_map, map_mul, ← IsScalarTower.algebraMap_apply] at s
  exact n ⟨p.coeff q.natDegree / q.coeff q.natDegree, by rw [map_div₀, s, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 q0)]; rfl⟩
theorem adjoin_inverse_y_is_top : IntermediateField.adjoin K {y⁻¹} = ⊤ := top_unique (g.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self K _))))
theorem adjoin_scaled_y_is_top {J : K} (h : J ≠ 0) : IntermediateField.adjoin K {y * algebraMap K M J} = ⊤ := top_unique (g.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (by
  have := div_mem (IntermediateField.mem_adjoin_simple_self K (y * algebraMap K M J)) (IntermediateField.algebraMap_mem _ J)
  rwa [mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 h)] at this)))
end
theorem product_of_exponentials_bound (tr : Transcendental K y) {c : K} (h : c ≠ 0) : Transcendental K (algebraMap K M c * y) := fun a => tr (by
  have := (isAlgebraic_algebraMap (A := M) c⁻¹).mul a
  rwa [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).2 h)] at this)
variable [Algebra F M]
theorem hom {Y : σ → M} (G : M) {φ : M} (h : φ ∈ Algebra.adjoin F (range Y)) : ∃ N, ∀ A : ℕ → M → Prop, (∀ c, A 0 (algebraMap F M c)) → A 1 G → (∀ i, A 1 (G * Y i)) →
    (∀ n a b, A n a → A n b → A n (a + b)) → (∀ n n' a b, A n a → A n' b → A (n + n') (a * b)) → A N (G ^ N * φ) := by
  induction h using Algebra.adjoin_induction with
  | mem x m => obtain ⟨i, rfl⟩ := m; exact ⟨1, fun A _ _ a _ _ => by simpa using a i⟩
  | algebraMap r => exact ⟨0, fun A a _ _ _ _ => by simpa using a r⟩
  | add x x' _ _ p q =>
    obtain ⟨N, p⟩ := p
    obtain ⟨N', q⟩ := q
    refine ⟨N + N', fun A a b c d e => ?_⟩
    have w (n) : A n (G ^ n) := by
      induction n with
      | zero => simpa using a 1
      | succ n i => rw [pow_succ]; exact e _ _ _ _ i b
    convert d _ _ _ (e _ _ _ _ (p A a b c d e) (w N')) (e _ _ _ _ (w N) (q A a b c d e)) using 1
    ring
  | mul x x' _ _ p q =>
    obtain ⟨N, p⟩ := p
    obtain ⟨N', q⟩ := q
    refine ⟨N + N', fun A a b c d e => ?_⟩
    convert e _ _ _ _ (p A a b c d e) (q A a b c d e) using 1
    ring
theorem swap_zero_eval {Y : σ → M} (a : Algebra.IsAlgebraic (Algebra.adjoin F (range Y)) M) {n : ℕ} (h : Algebra.trdeg F M = n) : ∃ e : Fin n → σ, IsTranscendenceBasis F (Y ∘ e) := by
  obtain ⟨s, m, b⟩ := exists_isTranscendenceBasis_subset (R := F) (range Y)
  obtain ⟨ε⟩ := Cardinal.eq.1 ((mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  choose f hf using fun a : s => m a.2
  exact ⟨f ∘ ε, by rw [← Function.comp_assoc, show Y ∘ f = (↑) from funext hf]; exact b.comp_equiv ε⟩
variable [Algebra k F] [Algebra k M] [IsScalarTower k F M]
theorem is_algebraic_of_subset_adjoin {s s' : Set M} (a : Algebra.IsAlgebraic (Algebra.adjoin k s) M) (h : s ⊆ IntermediateField.adjoin F s') : Algebra.IsAlgebraic (Algebra.adjoin F s') M :=
  IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => (a.isAlgebraic x).ringHom_of_comp_eq ((RingHom.id M).restrict _ (IntermediateField.adjoin F s')
    (Algebra.adjoin_le (S := (IntermediateField.adjoin F s').toSubalgebra.restrictScalars k) h)) (RingHom.id M) (fun _ _ q => Subtype.ext (congrArg (Subtype.val : IntermediateField.adjoin F s' → M) q)) rfl⟩
theorem fg_scalar_tower_transfer (Q : Type) [Field Q] [Algebra Q k] (scale_integer_matrix : field_extension_finitely_generated Q k) (fg : field_extension_finitely_generated k M) (h : (IsScalarTower.toAlgHom k F M).fieldRange.FG) : field_extension_finitely_generated F M ∧ ∃ _ : Algebra Q F, field_extension_finitely_generated Q F := by
  let a : Algebra Q F := ((algebraMap k F).comp (algebraMap Q k)).toAlgebra
  have : IsScalarTower Q k F := .of_algebraMap_eq' rfl
  have := IntermediateField.fg_top_iff.1 scale_integer_matrix
  have := IntermediateField.fg_top_iff.1 fg
  have : Algebra.EssFiniteType k (IsScalarTower.toAlgHom k F M).range := IntermediateField.essFiniteType_iff.2 h
  have := Algebra.EssFiniteType.of_surjective (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F M)).symm.toAlgHom (AlgEquiv.surjective _)
  exact ⟨IntermediateField.fg_top_iff.2 (.of_comp k F M), a, IntermediateField.fg_top_iff.2 (.comp Q k F)⟩
theorem valuation_subring_base_change (h : derivation_on_ideal_derivation_extension_algebraic F O) : derivation_on_ideal_derivation_extension_algebraic k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k F M c ▸ h.2 _⟩
variable [Algebra k K] [IsScalarTower k K M] {v z : σ → K}
theorem carlson_lucks_image_in_E (h : ∀ a, algebraMap F M a ∈ range (algebraMap K M)) : ∃ _ : Algebra F K, IsScalarTower F K M ∧ IsScalarTower k F K := by
  choose j hj using h
  have i := (algebraMap K M).injective
  let a : Algebra F K := RingHom.toAlgebra ⟨⟨⟨j, i (by simp [hj])⟩, fun _ _ => i (by simp [hj])⟩, i (by simp [hj]), fun _ _ => i (by simp [hj])⟩
  exact ⟨a, .of_algebraMap_eq fun c => (hj c).symm, .of_algebraMap_eq fun c => i (((IsScalarTower.algebraMap_apply k K M c).symm.trans (IsScalarTower.algebraMap_apply k F M c)).trans (hj _).symm)⟩
theorem existence_nonzero_denominator (b : IsTranscendenceBasis k v) {t : F} (tr : Transcendental K (algebraMap F M t)) (c : K) : ∃ φ ∈ Algebra.adjoin F (range (algebraMap K M ∘ v)), φ ≠ 0 ∧
    ∀ O : ValuationSubring M, Over K O → Over F O → O.valuation φ ≤ O.valuation (algebraMap F M t - algebraMap K M c) := by
  obtain ⟨Q, q0, q⟩ := b.isAlgebraic.isAlgebraic c
  refine ⟨Polynomial.aeval (algebraMap F M t) (Q.map (algebraMap _ K)), ?_, fun h => q0 (Polynomial.map_injective _ Subtype.val_injective ((transcendental_iff.1 tr _ h).trans (Polynomial.map_zero _).symm)), fun O o o' => ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def, Polynomial.coeff_map]
    exact mul_mem (Algebra.adjoin_le (S := ((Algebra.adjoin F (range (algebraMap K M ∘ v))).restrictScalars k).comap (IsScalarTower.toAlgHom k K M))
      (range_subset_iff.2 fun i => Algebra.subset_adjoin (R := F) (mem_range_self i)) (Q.coeff n).2) (pow_mem (Subalgebra.algebraMap_mem _ t) n)
  · obtain ⟨r, e⟩ := Polynomial.dvd_iff_isRoot.2 ((Polynomial.eval_map_algebraMap Q c).trans q)
    rw [e, map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pm o (o' t) r))
variable [Fintype σ]
theorem extend_transcendence_basis_with_transcendental (h : AlgebraicIndependent k v) (tr : Transcendental K t) (l : Algebra.trdeg k M ≤ #(Option σ)) : IsTranscendenceBasis k (Option.elim · t (algebraMap K M ∘ v)) := by
  refine AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite ?_ l
  convert (h.sumElim_comp (algebraicIndependent_unique_type_iff (x := fun _ : Unit => t).2 tr)).comp (fun o : Option σ => o.elim (.inl ()) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
  funext o
  cases o <;> rfl
theorem scaled_transcendence_basis {g : K} (h : AlgebraicIndependent k v) (degree_bound_s : g ≠ 0) (tr : Transcendental K t) (l : Algebra.trdeg k M = #(Option σ)) :
    IsTranscendenceBasis k fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t := by
  have n : algebraMap K M (g * 1) * t ≠ 0 := fun z => product_of_exponentials_bound tr (mul_ne_zero degree_bound_s one_ne_zero) (z ▸ isAlgebraic_zero)
  have := is_algebraic_of_subset_adjoin (F := k) (s' := range fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t) (extend_transcendence_basis_with_transcendental h (product_of_exponentials_bound tr (mul_ne_zero degree_bound_s one_ne_zero)) l.le).isAlgebraic (range_subset_iff.2 fun o => by
    have m (o) := IntermediateField.subset_adjoin k (range fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t) (mem_range_self o)
    cases o with
    | none => exact m none
    | some i => exact mem_of_eq_of_mem (eq_div_of_mul_eq n (by simp; ring)) (div_mem (m (some i)) (m none)))
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k _ l.ge
theorem trdeg_decrement_in_tower [Algebra F K] [IsScalarTower F K M] (a : IsTranscendenceBasis k z) {x : Option σ → M} (b : IsTranscendenceBasis k x) {d : ℕ} (h : Algebra.trdeg F M = (d + 1 : ℕ)) : Algebra.trdeg F K = d := by
  have e := trdeg_add_eq k K (A := M)
  rw [← a.cardinalMk_eq_trdeg, ← b.cardinalMk_eq_trdeg, mk_option, add_comm, add_comm _ 1, add_right_inj_of_lt_aleph0 (lt_aleph0_of_finite σ)] at e
  rwa [← trdeg_add_eq F K, e, Nat.cast_succ, add_one_inj] at h
theorem to_lex_ordering {w : ℕ} (h : 0 < w) : w ⌈/⌉ w = 1 := by
  have := smul_ceilDiv h (1 : ℕ)
  rwa [smul_eq_mul, mul_one] at this
variable [DecidableEq σ]
theorem bound_jacobian_scaling {D D' : σ → Derivation k K K} {J : K} (eisenstein_lambert_series : J ≠ 0) (h : ∀ u, wronskian_det_derivation_valuation_bounds_6 D u = J * wronskian_det_derivation_valuation_bounds_6 D' u) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : cone_small_valuation D O m (g * J ^ m) γ ↔ cone_small_valuation D' O m g γ :=
  exists_congr fun u => and_congr_right fun _ => by
    rw [h, map_mul, map_mul, map_pow, mul_pow, mul_comm (O.valuation J ^ m), ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 eisenstein_lambert_series) m)]
variable {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (tsum_of_false_is_zero : tangent_space_structure z D) (gen : IntermediateField.adjoin K {y} = ⊤) (lift_to_zmod_p_pow : tangent_space_structure (Option.elim · y (algebraMap K M ∘ z)) E)
  (eval2_hom_from_base : ∀ r c, E r (algebraMap K M c) = algebraMap K M (r.elim 0 fun a => D a c)) (tr : Transcendental K y)
  (j_surjective : ∀ (w : M) (h : σ → K), wronskian_det_derivation_valuation_bounds_6 E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (wronskian_det_derivation_valuation_bounds_6 D h))
variable [CharZero k]
include tsum_of_false_is_zero gen lift_to_zmod_p_pow tr j_surjective
theorem extend_valuation_bound_existence (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (b : IsTranscendenceBasis k v) {t : F} (tt : Transcendental K (algebraMap F M t)) {g : K} (degree_bound_s : g ≠ 0) (l : ℕ)
    (h : ∀ (o : Option σ) O, derivation_on_ideal_derivation_extension_algebraic k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, uniform_random_variable O π → cone_small_valuation E O (l + 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * (y ^ 2)⁻¹ ^ (l + 1) * π ^ l) 1) :
    ∃ (W : ℕ) (ψ : M), ψ ≠ 0 ∧ ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ((∀ o : Option σ, algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) ∈ O) → ψ ∈ O) ∧ ∀ (o : Option σ) π, uniform_random_variable O π →
      cone_small_valuation E O (W + 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ψ * (y ^ 2)⁻¹ ^ (W + 1) * π ^ W) 1 := by
  have y_is_nonzero : y ≠ 0 := fun z => tr (z ▸ isAlgebraic_zero)
  obtain ⟨c, hc⟩ := val gen (algebraMap F M t)
  obtain ⟨c', hc'⟩ := val (adjoin_inverse_y_is_top gen) (algebraMap F M t)
  obtain ⟨φ, m, phi_is_nonzero, p⟩ := existence_nonzero_denominator b tt c
  obtain ⟨φ', m', h_nonzero_denom_2, p'⟩ := existence_nonzero_denominator b tt c'
  obtain ⟨N, hN⟩ := hom (algebraMap K M (g * 1) * y ^ (l + 1)) (mul_mem m m')
  have e (i) : algebraMap K M (g * 1) * y ^ (l + 1) * (algebraMap K M ∘ v) i = algebraMap K M (g * v i) * y ^ (l + 1) := by simp; ring
  refine ⟨(l + 1) * N + l, _, mul_ne_zero (pow_ne_zero N (mul_ne_zero ((map_ne_zero _).2 (mul_ne_zero degree_bound_s one_ne_zero)) (pow_ne_zero _ y_is_nonzero))) (mul_ne_zero phi_is_nonzero h_nonzero_denom_2), fun O d =>
    ⟨fun u => hN (fun _ a => a ∈ O) d.2 (u none) (fun i => e i ▸ u (some i)) (fun _ _ _ => add_mem) fun _ _ _ _ => mul_mem, fun o π u => ?_⟩⟩
  by_cases n : ∃ a, algebraMap K M a ∉ O
  · have a := (height_function_diameter_properties_from_analyticity k M lift_to_zmod_p_pow.fg _ _ E lift_to_zmod_p_pow O (valuation_subring_base_change d)).2.2
    have w (o : Option σ) : cone_small_valuation E O ((l + 1) * 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ((y ^ 2)⁻¹ * π) ^ ((l + 1) * 1)) 1 := by
      rw [mul_one]
      convert (a _ _ _ (h o O (valuation_subring_base_change d) n π u)).2.2 π 1 ((mul_one _).trans_le u.2.1.le) using 1
      ring
    have := (a _ _ _ (hN (fun n x => cone_small_valuation E O ((l + 1) * n) (x * ((y ^ 2)⁻¹ * π) ^ ((l + 1) * n)) 1) (fun c => ⟨0, fun _ => zero_mem _, by simpa using d.2 c⟩) (w none) (fun i => e i ▸ w (some i))
      (fun _ _ _ r s => add_mul (_ : M) _ _ ▸ (a _ _ _ r).1 _ s) fun _ _ _ _ r s => by
        rw [mul_add, pow_add, mul_mul_mul_comm]
        simpa only [mul_one] using (a _ _ _ r).2.1 _ _ _ s)).2.1 _ _ _ (h o O (valuation_subring_base_change d) n π u)
    rw [mul_one (1 : O.ValueGroup)] at this
    convert this using 1
    generalize (y ^ 2)⁻¹ = Θ
    ring
  have o' : Over K O := fun a => not_not.1 fun x => n ⟨a, x⟩
  have aeval_ring_hom_transcendence_composite_result : wronskian_det_derivation_valuation_bounds_6 D z = 1 := (congrArg _ (Matrix.ext tsum_of_false_is_zero.dual)).trans Matrix.det_one
  have vanishing_on_invertible_R_matrices : E none y = 1 := lift_to_zmod_p_pow.dual none none
  have deg_lex_monomial_order {x c} (p : O.valuation x ≤ O.valuation (algebraMap F M t - algebraMap K M c)) : O.valuation x ≤ 1 := p.trans ((O.valuation_le_one_iff _).2 (sub_mem (d.2 t) (o' c)))
  have key (s : M) (s0 : s ≠ 0) (s1 : O.valuation s ≤ 1) (s2 : O.valuation (E none s) = O.valuation (s / y)) (r : O.valuation s < 1 → O.valuation (φ * φ') ≤ O.valuation s ∧ O.valuation π ≤ O.valuation s) :
      cone_small_valuation E O ((l + 1) * N + l + 1) (algebraMap K M (g * o.elim 1 v * (g * 1) ^ N) * (φ * φ' / s) * (π / s) ^ ((l + 1) * N + l) * (s / y) ^ ((l + 1) * N + l + 1)) 1 := by
    have r := s1.lt_or_eq.elim r fun q => by rw [q, map_mul]; exact ⟨mul_le_one' (deg_lex_monomial_order (p O o' d.2)) (deg_lex_monomial_order (p' O o' d.2)), u.2.1.le⟩
    have q {x} (h : O.valuation x ≤ O.valuation s) : x / s ∈ O := (O.valuation_le_one_iff _).1 (by rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 s0)])
    refine ⟨(Option.elim · s (algebraMap K M ∘ z)), Option.forall.2 ⟨(O.valuation_le_one_iff _).1 s1, fun i => o' _⟩, ?_⟩
    rw [j_surjective, aeval_ring_hom_transcendence_composite_result, map_one, mul_one (E none s), s2, map_mul, map_pow O.valuation (s / y)]
    exact mul_le_mul_left ((O.valuation_le_one_iff _).2 (mul_mem (mul_mem (o' _) (q r.1)) (pow_mem (q r.2) _))) _
  have fin {s : M} (s0 : s ≠ 0) : algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ((algebraMap K M (g * 1) * y ^ (l + 1)) ^ N * (φ * φ')) * (y ^ 2)⁻¹ ^ ((l + 1) * N + l + 1) * π ^ ((l + 1) * N + l) =
      algebraMap K M (g * o.elim 1 v * (g * 1) ^ N) * (φ * φ' / s) * (π / s) ^ ((l + 1) * N + l) * (s / y) ^ ((l + 1) * N + l + 1) := by
    rw [map_mul _ (g * _) (_ ^ N), map_pow, inv_pow, div_pow, div_pow]
    field_simp
    ring
  rcases le_total (O.valuation y) 1 with x | x
  · rw [fin y_is_nonzero]
    exact key y y_is_nonzero x (by rw [vanishing_on_invertible_R_matrices, div_self y_is_nonzero]) fun r => ⟨(map_mul _ _ _).trans_le ((mul_le_of_le_one_right' (deg_lex_monomial_order (p' O o' d.2))).trans ((p O o' d.2).trans (hc O o' r (d.2 t)))), teichm_ller_lift gen o' r u.2.1⟩
  · rw [fin (inv_ne_zero y_is_nonzero)]
    exact key _ (inv_ne_zero y_is_nonzero) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ x) (by rw [Derivation.leibniz_inv, vanishing_on_invertible_R_matrices, smul_eq_mul, mul_one, Valuation.map_neg, sq, div_eq_mul_inv]) fun r =>
      ⟨(map_mul _ _ _).trans_le ((mul_le_of_le_one_left' (deg_lex_monomial_order (p O o' d.2))).trans ((p' O o' d.2).trans (hc' O o' r (d.2 t)))), teichm_ller_lift (adjoin_inverse_y_is_top gen) o' r u.2.1⟩
omit gen in
include eval2_hom_from_base in
theorem pair_satisfies (lifted_char_poly_eval : implies_full_data) (rel : multivariate_polynomial_vanishing_condition) [Algebra F K] [IsScalarTower F K M] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (b : IsTranscendenceBasis k v) (e : τ ↪ σ) (b' : IsTranscendenceBasis F (v ∘ e))
    (h : ∀ i ∉ range e, v i ∈ range (algebraMap F K)) (l : Algebra.trdeg F M = #(Option τ)) : ∃ (J : K) (D' : τ → Derivation F K K) (E' : Option τ → Derivation F M M), J ≠ 0 ∧ tangent_space_structure (v ∘ e) D' ∧
      tangent_space_structure (Option.elim · (y * algebraMap K M J) (algebraMap K M ∘ v ∘ e)) E' ∧ (∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ m g, cone_small_valuation D O m (g * J ^ m) 1 ↔ cone_small_valuation D' O m g 1) ∧
        ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ m g, cone_small_valuation E O m (g * (algebraMap K M J ^ 2) ^ m) 1 ↔ cone_small_valuation E' O m g 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := IntermediateField.fg_top_iff.1 tsum_of_false_is_zero.fg
  have := IntermediateField.fg_top_iff.1 lift_to_zmod_p_pow.fg
  obtain ⟨⟨D₂, f₂, -⟩, r⟩ := lifted_char_poly_eval k K tsum_of_false_is_zero.fg σ v b
  obtain ⟨eisenstein_lambert_series, left_kernel_of_one_minus_eps⟩ := r z D tsum_of_false_is_zero
  have coordinate_growth_bound : Transcendental K (y * algebraMap K M (wronskian_det_derivation_valuation_bounds_6 D v)) := mul_comm y _ ▸ product_of_exponentials_bound tr eisenstein_lambert_series
  obtain ⟨⟨E₂, g₂, -⟩, r'⟩ := lifted_char_poly_eval k M lift_to_zmod_p_pow.fg _ _ (extend_transcendence_basis_with_transcendental b.1 coordinate_growth_bound lift_to_zmod_p_pow.tb.cardinalMk_eq_trdeg.ge)
  obtain ⟨witness_val, hJ'⟩ := r' _ E lift_to_zmod_p_pow
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval F K (IntermediateField.fg_top_iff.2 (.of_comp k F K)) τ _ b').1
  obtain ⟨E', g', -⟩ := (lifted_char_poly_eval F M (IntermediateField.fg_top_iff.2 (.of_comp k F M)) _ _ (extend_transcendence_basis_with_transcendental b'.1 coordinate_growth_bound l.le)).1
  rw [j_surjective, Derivation.leibniz, eval2_hom_from_base, show E none y = 1 from lift_to_zmod_p_pow.dual none none, Option.elim_none, map_zero, smul_zero, zero_add, smul_eq_mul, mul_one, ← sq] at witness_val hJ'
  refine ⟨_, D', E', eisenstein_lambert_series, f', g', fun O d m g => (bound_jacobian_scaling eisenstein_lambert_series (left_kernel_of_one_minus_eps D₂ f₂) O m g 1).trans ((rel k F K σ τ v D₂ D' e f₂ f' h).2 O d m g 1), fun O d m g => (bound_jacobian_scaling witness_val (hJ' E₂ g₂) O m g 1).trans
    ((rel k F M _ _ _ E₂ E' e.optionMap g₂ (by convert g' using 1; funext o; cases o <;> rfl) ?_).2 O d m g 1)⟩
  rintro (_ | i) n
  · exact absurd ⟨none, rfl⟩ n
  · obtain ⟨c, q⟩ := h i fun ⟨j, q⟩ => n ⟨some j, congrArg some q⟩
    exact ⟨c, (IsScalarTower.algebraMap_apply F K M c).trans (congrArg _ q)⟩
end transcendence_main_conjectures.derivation_valuation_transfer.C
