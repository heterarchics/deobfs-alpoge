import Proofs.valuation_covering_conditions
import Proofs.valuation_approximation_4
import Proofs.transcendence_basis_embedding
import Proofs.valuation_subring_integrality_2

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_comap_integrality.W
open IntermediateField Set derivation_approximation_framework transcendence_main_conjectures.W
open reduction_valuation_roth (Over)
open scoped Classical
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
theorem over_comap_valuation_subring {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c =>
  show algebraMap F K (algebraMap k F c) ∈ O from IsScalarTower.algebraMap_apply k F K c ▸ o c
omit [Field k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] in
theorem valuation_lt_one_exists_in_base [Algebra.IsAlgebraic F K] (O : ValuationSubring K) {x : K} (n : x ≠ 0) (h : O.valuation x < 1) : ∃ π ≠ (0 : F), O.valuation (algebraMap F K π) < 1 := by
  by_contra! q
  have all : ∀ c, algebraMap F K c ∈ O := fun c => by
    rcases eq_or_ne c 0 with rfl | c0
    · rw [map_zero]; exact O.zero_mem
    · have := q _ (inv_ne_zero c0)
      rw [map_inv₀, map_inv₀, one_le_inv₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
      exact (O.valuation_le_one_iff _).1 this
  obtain ⟨p, m, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) x⁻¹).isIntegral
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K) (x := x⁻¹)).1
    ⟨p.map ((algebraMap F K).codRestrict O all), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩
  have : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (hy ▸ y.2)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n)] at this
  exact this.not_gt h
theorem pad_to_width [Fintype σ] [DecidableEq σ] [Algebra.IsAlgebraic F K] {A : Finset F} {O : ValuationSubring K} (h : valuation_derivation_degree k σ (A.image (algebraMap F K)) O) :
    valuation_derivation_degree k σ A (O.comap (algebraMap F K)) := by
  obtain ⟨m, u, i, d, hu⟩ := h
  obtain ⟨π, z, p⟩ := valuation_lt_one_exists_in_base (F := F) O (d.1.1.ne_zero i) d.2.1
  have : ∀ l, ∃ w, (l ≠ i → w ∈ A) ∧ algebraMap F K w = Function.update u i (algebraMap F K π) l := fun l => by
    rcases eq_or_ne l i with rfl | n
    · exact ⟨π, fun q => absurd rfl q, by rw [Function.update_self]⟩
    · obtain ⟨w, a, b⟩ := Finset.mem_image.1 (hu l n)
      exact ⟨w, fun _ => a, by rw [Function.update_of_ne n, b]⟩
  choose w period_matrix_col0 period_matrix_col1 using this
  have d' := valuation_approximation_main.injective_update d ((map_ne_zero _).2 z) p
  rw [← funext period_matrix_col1] at d'
  refine ⟨fun b q => m _ (Finset.mem_image_of_mem _ q), w, i, ⟨.of_comp (IsScalarTower.toAlgHom k F K) (algebraMap F K).injective d'.1,
    (dvr_prime_ideal_valuation.exists_nonzero_poly_vanishing_at_point.swap_sum_components O _).lt_one_iff_lt_one.2 d'.2.1, fun P a b => (dvr_prime_ideal_valuation.exists_nonzero_poly_vanishing_at_point.swap_sum_components O _).eq_one_iff_eq_one.2 ?_⟩, period_matrix_col0⟩
  rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
  exact d'.2.2 P a b
theorem block_to_move_alt (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) : transcendence_main_conjectures.W.prop_covering_without_solutions := by
  intro k F K _ _ _ _ _ _ _ _ fin n T₀ Ξ T color_branch_selection un O o
  obtain ⟨A, β, h, sub, mem, norm_ratio_bound_special⟩ := color_branch_selection _ (over_comap_valuation_subring o)
  obtain ⟨D, f, hD⟩ := norm_ratio_bound_special.shift_deriv
  have fg : field_extension_finitely_generated k K := field_extension_finitely_generated.trans f.fg (fg_top F K)
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k K fg (Fin n) _ f.tb.algebraMap_comp).1
  have cm : ∀ a x, D' a (algebraMap F K x) = algebraMap F K (D a x) := dvr_transcendence_basis_embedding.swap_sum_components (F := k) (IsScalarTower.toAlgHom k F K) f.tb f.dual f'.dual
  have im : ∀ {b}, b ∈ A → algebraMap F K b ∈ A.image (algebraMap F K) := Finset.mem_image_of_mem _
  have up : ∀ {a}, stabilized_up_to_n k A a → stabilized_up_to_n k (A.image (algebraMap F K)) (algebraMap F K a) := fun q O o m => q _ (over_comap_valuation_subring o) fun b c => m _ (im c)
  have u1 : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A.image (algebraMap F K), b ∈ O) → O.valuation (algebraMap F K β) = 1 →
      ∀ τ ∈ T₀ ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun O o m e τ t =>
    (dvr_prime_ideal_valuation.exists_nonzero_poly_vanishing_at_point.swap_sum_components O _).eq_one_iff_eq_one.1 (norm_ratio_bound_special.unit _ (over_comap_valuation_subring o) (fun b c => m _ (im c)) ((dvr_prime_ideal_valuation.exists_nonzero_poly_vanishing_at_point.swap_sum_components O _).eq_one_iff_eq_one.2 e) τ t)
  have log_cubed_bound : ∀ i, stabilized_up_to_n k (A.image (algebraMap F K)) (algebraMap F K (h i) * D' i (algebraMap F K β) / algebraMap F K β) := fun i => by
    rw [cm, ← map_mul, ← map_div₀]
    exact up (hD i).1
  refine ⟨A.image (algebraMap F K), algebraMap F K β, algebraMap F K ∘ h, by rw [Finset.coe_image]; exact image_mono sub, Finset.forall_mem_image.2 mem,
    ⟨im norm_ratio_bound_special.mem.1, (map_ne_zero _).2 norm_ratio_bound_special.mem.2.1, fun i => im (norm_ratio_bound_special.mem.2.2 i)⟩, fun O o m e τ t => ?_, D', f', fun i => ⟨log_cubed_bound i, fun a ha => ?_⟩⟩
  · rcases t with t | ⟨i, rfl⟩
    · exact (un O o fun τ t => u1 O o m e τ (.inl t)).2 τ t
    · exact u1 O o m e _ (.inr ⟨i, rfl⟩)
  refine algebraic_integral_closure_valuation_characterization k K fg (Fin n) _ D' f' _ ⟨fun x => ?_⟩ _ fun O pa => ?_
  · exact (f'.tb.isAlgebraic_field.1 x).tower_top_of_subalgebra_le (A := (adjoin k (range (algebraMap F K ∘ h))).toSubalgebra) (B := (adjoin k _).toSubalgebra)
      (adjoin.mono k _ _ (range_subset_iff.2 fun i => im (norm_ratio_bound_special.mem.2.2 i)))
  have o : Over k O := let ⟨u, i, d, _⟩ := pa.2; (valuation_extension_property_instance k K fg (Fin n) O u i d).1.2
  rcases ((O.valuation_le_one_iff _).2 (pa.1 _ (im norm_ratio_bound_special.mem.1))).lt_or_eq with e | e
  · refine (O.valuation_le_one_iff _).1 (((weierstrass_main_theorem k K fg (Fin n) _ O (algebraMap F K (h i) • D' i) pa).2 _ ((map_ne_zero _).2 norm_ratio_bound_special.mem.2.1) e
      (Finset.forall_mem_image.2 fun b c => ?_) (log_cubed_bound i O o pa.1) a).trans ((O.valuation_le_one_iff _).2 (ha O o pa.1)))
    rw [Derivation.smul_apply, smul_eq_mul, cm, ← map_mul]
    exact up ((hD i).2 b fun _ _ m => m b c) O o pa.1
  · obtain ⟨-, D₁, f₁, derivation_value_valuation_bound⟩ := ((instance_derivation k F f.fg (Fin n) h D f T₀ A β norm_ratio_bound_special).2 _ (pad_to_width pa)).1 ((dvr_prime_ideal_valuation.exists_nonzero_poly_vanishing_at_point.swap_sum_components O _).eq_one_iff_eq_one.2 e)
    obtain rfl := (lifted_char_poly_eval k F f.fg (Fin n) h f.tb).1.unique f f₁
    refine O.mul_mem _ _ (pa.1 _ (im (norm_ratio_bound_special.mem.2.2 i))) ((un O o fun τ t => u1 O o pa.1 e τ (.inl t)).1 ((D' i).restrictScalars ℤ) ?_ a trivial (ha O o pa.1))
    rintro _ ⟨x, rfl⟩ m
    exact (cm i x).symm ▸ derivation_value_valuation_bound i x trivial m
end transcendence_main_conjectures.valuation_comap_integrality.W
