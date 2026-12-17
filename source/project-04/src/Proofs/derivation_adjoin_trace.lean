import Proofs.residue_map_ring_hom
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem basis_repr_decomposition [Algebra K K'] [CompatibleResidueMapClass W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (residue_field_of_W W) (reduction_mod_W W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ reduction_mod_W W' a = ∑ i, reduction_mod_W W (b.repr a i) • reduction_mod_W W' (b i) := by
  have c := coeff_in_W_of_sum_mem b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← map_sum_smul_eq_sum_smul_map b li _ _ c, b.sum_repr]⟩
theorem trace_and_rank_formula [Algebra K K'] [CompatibleResidueMapClass W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (residue_field_of_W W) (reduction_mod_W W' ∘ b)) :
    finrank (residue_field_of_W W) (residue_field_of_W W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (residue_field_of_W W) _ (reduction_mod_W W' a) = reduction_mod_W W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (residue_field_of_W W) (residue_field_of_W W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
    rw [(basis_repr_decomposition b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = reduction_mod_W W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (reduction_mod_W W' a) i = reduction_mod_W W (b.repr a i) := fun a h i => by
    rw [(basis_repr_decomposition b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (gen_mem_W_prime b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (basis_repr_decomposition b li (m i)).1 i, ?_⟩
  rw [norm_sum_x _ _ fun i _ => (basis_repr_decomposition b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← indicator_multiplicative_on_set h (gen_mem_W_prime b li i), r _ (m i)]

theorem extend_derivations_to_adjoin [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [CompatibleResidueMapClass V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [CompatibleResidueMapClass U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (residue_field_of_W U) (reduction_mod_W W ∘ b))
    (independent_2 : AlgebraicIndependent (residue_field_of_W V) (reduction_mod_W W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : reduction_mod_W W (n.factorial : ℕ) ≠ 0) :
    ∃ D', dual_pair_separation (k := residue_field_of_W V) (reduction_mod_W W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (reduction_mod_W W a) = reduction_mod_W W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ reduction_mod_W W a ∈ adjoin (residue_field_of_W V) (Set.range (reduction_mod_W W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [indicator_multiplicative_on_set x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [norm_one_residue_norm_map]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [indicator_additive_on_set x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [indicator_of_zero_is_zero]; exact zero_mem _⟩ }
  have bound_value : ∀ j, z j ∈ W := fun j => reduction_nonzero_implies_mem (independent_2.linearIndependent.ne_zero j)
  have h_mem_s : ∀ j, z j ∈ S := fun j => ⟨bound_value j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨mem_iff_algebraMap_mem.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← reduction_map_compat_algebraMap (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have algebra_map_to_quotient : ∀ u ∈ S, reduction_mod_W W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨reduction_nonzero_inv_mem r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (reduction_nonzero_inv_mem r) 2)) (h.2.1 i), by rw [residue_map_inv r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (residue_field_of_W V) (reduction_mod_W W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (residue_field_of_W V)).linearIndependent.map' (MvPolynomial.aeval (reduction_mod_W W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 independent_2)
    convert this using 1
    funext m
    rw [Function.comp_apply, residue_map_finset_prod _ _ fun j _ => pow_mem (bound_value j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, reduction_map_pow (bound_value _)]
  have linear_form_of_set : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, reduction_mod_W W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := exists_factor_nonzero_map _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [norm_one_residue_norm_map]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (h_mem_s j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, reduction_mod_W W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := linear_form_of_set P
    obtain ⟨q', u', h', r', x'⟩ := linear_form_of_set Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (algebra_map_to_quotient _ h' r'), ?_, e.trans ?_⟩
    · rw [indicator_multiplicative_on_set h.1 (reduction_nonzero_inv_mem r'), residue_map_inv r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have element_of_S_j : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((mem_iff_algebraMap_mem (W' := W)).2 h) (reduction_nonzero_inv_mem r)
    rw [e, mul_inv_cancel_right₀ (reduction_nonzero_implies_ne_zero r)] at this
    rw [e]
    exact mul_mem (cS q (mem_iff_algebraMap_mem.1 this)) m
  have derivation_value_valuation_bound : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := element_of_S_j _ ((basis_repr_decomposition b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (gen_mem_W_prime b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have joint_filter : ∀ i, ∀ a ∈ W, reduction_mod_W W a = 0 → reduction_mod_W W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := exists_factor_nonzero_map b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, indicator_of_zero_is_zero]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [reduction_map_eq_zero_iff h, e, map_mul, map_mul, reduction_nonzero_valuation_eq_one u, reduction_nonzero_valuation_eq_one r', mul_one, mul_one] at r
    rw [reduction_map_eq_zero_iff (derivation_value_valuation_bound i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (derivation_value_valuation_bound i _ (mul_mem m.1 (reduction_nonzero_implies_mem u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (residue_field_of_W V) (residue_field_of_W W) (residue_field_of_W W), ∀ a ∈ W, D' (reduction_mod_W W a) = reduction_mod_W W (D i a) := fun i => by
    obtain ⟨T, t⟩ := reduction_map_lift_addMonoidHom (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (derivation_value_valuation_bound i) (joint_filter i)
    replace t : ∀ a ∈ W, T (reduction_mod_W W a) = reduction_mod_W W (D i a) := t
    have t1 : ∀ (c : residue_field_of_W V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := residue_map_surjective_residue_ring_homomorphism c
      obtain ⟨x, hx, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
      rw [← reduction_map_smul_compat hc hx, t _ (smul_mem' hc hx), t _ hx, ← reduction_map_smul_compat hc (derivation_value_valuation_bound i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
      obtain ⟨y, hy, rfl⟩ := residue_map_surjective_residue_ring_homomorphism y
      rw [← indicator_multiplicative_on_set hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, indicator_additive_on_set (mul_mem hx (derivation_value_valuation_bound i y hy)) (mul_mem hy (derivation_value_valuation_bound i x hx)),
        indicator_multiplicative_on_set hx (derivation_value_valuation_bound i y hy), indicator_multiplicative_on_set hy (derivation_value_valuation_bound i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (residue_field_of_W V) (Set.range (reduction_mod_W W ∘ z))) (Set.range (reduction_mod_W W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
    rw [(basis_repr_decomposition b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, reduction_map_compat_algebraMap]
    exact Submodule.smul_mem _ (⟨_, (element_of_S_j _ ((basis_repr_decomposition b li h).1 j)).2.2⟩ : adjoin (residue_field_of_W V) (Set.range (reduction_mod_W W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (residue_field_of_W V) (Set.range (reduction_mod_W W ∘ z))) (residue_field_of_W W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, independent_2, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨derivation_value_valuation_bound i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (bound_value j), du]
    split_ifs
    exacts [norm_one_residue_norm_map, indicator_of_zero_is_zero]
  · have e := Algebra.trace_algebraMap (S := residue_field_of_W W) (1 : adjoin (residue_field_of_W V) (Set.range (reduction_mod_W W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (residue_field_of_W W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [reduction_map_natCast, y, Nat.cast_mul, ← e', zero_mul]

theorem adjoin_finite_charZero [Algebra 𝕜 K] [good_ring 𝕜 K] [Finite σ] (z : σ → K) : good_ring 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (good_ring.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime
namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open reduction_modulo_prime Filter IntermediateField
theorem reduction_preserves_trace_and_discriminant_foundations_2 : reduction_preserves_trace_and_derivatives 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => trace_and_rank_formula _ h, fun σ _ _ z D f => ?_⟩
  haveI := adjoin_finite_charZero (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.reduction_map_adjoin_preserved K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    eventually_ne_zero_valuation (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := reduction_map_lift_ringHom (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : CompatibleResidueMapClass (W _ p) (W K p) := ⟨β, e⟩
  exact extend_derivations_to_adjoin z D f.dual _ _ b h1 h2 h4 h5
end transcendence_bounded_freeness.char_zero_reduction_valuation
