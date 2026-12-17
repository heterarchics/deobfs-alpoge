import Proofs.parametrization_bound_framework
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
open Submodule construction_data_foundations
variable {ν : dimension_parameters} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : construction_data_foundations ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
theorem construction_data_foundations.e_monotone_in_n : S.E n a ≤ S.E (n + 1) a := by
  induction n generalizing a with
  | zero => exact le_sup_left
  | succ n ih => exact sup_le_sup_left (map_mono ih) _
theorem construction_data_foundations.density_condition_good_points_density.e_shift_formula (h : S.density_condition_good_points_density k) (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.lam_phi_x_submodule * S.V ^ c) (l' : c ≤ a) (j : ℕ) :
    S.E n (a + j) = S.V ^ j * S.E n a := by
  have it : ∀ {n}, (∀ b ≥ a, S.E n (b + 1) = S.V * S.E n b) → ∀ j, S.E n (a + j) = S.V ^ j * S.E n a := fun s j => by
    induction j with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ j ih => rw [← add_assoc, s _ (a.le_add_right j), ih, pow_succ', mul_assoc]
  have o : ∀ b ≥ a, S.V ^ (b + 1 - (ν.κ + 1)) = S.V * S.V ^ (b - (ν.κ + 1)) := fun b u => by
    rw [Nat.succ_sub (l.trans u), pow_succ']
  refine it ?_ j
  induction n with
  | zero => exact o
  | succ n ih =>
    intro b u
    obtain ⟨i, q⟩ := Nat.exists_eq_add_of_le (show a + c ≤ b * ν.δ by nlinarith [h.two])
    have e : S.V ^ (c + ν.δ) = S.lam_phi_x_submodule * S.V ^ c := hc.antisymm (mul_le.2 fun _ p _ r =>
      h.mul (h.map_aeval_2.2.2.1 p) r (add_comm _ _).le)
    have t := fun x g => (congrArg (S.T (b + 1) <| · * S.φ x * g) (pow_one S.lam)).symm.trans (h.T_lam_phi_mul_identity b 1 x g)
    rw [E, E, Submodule.mul_sup, o b u, Nat.succ_mul, q, show a + c + i + ν.δ = a + (c + ν.δ + i) by omega, add_assoc a, it ih, it ih,
      pow_add _ _ i, e, mul_assoc S.lam_phi_x_submodule, ← pow_add, mul_assoc, as_map_composition]
    refine congrArg _ (le_antisymm (map_le_iff_le_comap.2 (mul_le.2 ?_)) (mul_le.2 ?_))
    · rintro _ ⟨x, p, rfl⟩ g r
      exact mem_comap.2 ((t x g).symm ▸ mul_mem_mul p (mem_map_of_mem r) : S.T (b + 1) (S.lam * S.φ x * g) ∈ _)
    · rintro x p _ ⟨g, r, rfl⟩
      exact ⟨_, mul_mem_mul (mem_map_of_mem p) r, t x g⟩
theorem existence_of_bounded_filtration_index (h : S.density_condition_good_points_density k) {Δ : R} (m : Δ ∈ S.V ^ e) (z : Δ ≠ 0) (b : ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)))
    (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.lam_phi_x_submodule * S.V ^ c) (l' : c ≤ a) :
    ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), ∀ j, S.normalization_structure (a + j) n e := by
  have : Module.Finite Ω (S.V ^ (e + a - (ν.κ + 1)) :) := .of_fg (FG.pow (fg_span (Set.finite_range S.x)) _)
  have u : ∀ n, (S.E n a).map (LinearMap.mulLeft Ω Δ) ≤ S.V ^ (e + a - (ν.κ + 1)) := fun n => map_le_iff_le_comap.2 (b n a l)
  obtain ⟨n, r, s⟩ : ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), S.E n a = S.E (n + 1) a := by
    by_contra! c
    have : ∀ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :) + 1, n ≤ Module.finrank Ω ((S.E n a).map (LinearMap.mulLeft Ω Δ)) :=
      fun n => n.rec (fun _ => Nat.zero_le _) fun n ih r =>
        have := Submodule.finiteDimensional_of_le (u (n + 1))
        (ih (Nat.le_of_succ_le r)).trans_lt (finrank_lt_finrank_of_lt (map_strictMono_of_injective (mul_right_injective₀ z)
          (e_monotone_in_n.lt_of_ne (c n (Nat.le_of_succ_le_succ r)))))
    exact Nat.not_succ_le_self _ ((this _ le_rfl).trans (finrank_mono (u _)))
  refine ⟨n, r, fun j => ⟨by omega, fun i _ => ?_, Δ, m, z, b _ _ (by omega)⟩⟩
  rw [← h.e_shift_formula (by omega) hc (by omega), ← h.e_shift_formula (by omega) hc (by omega), Nat.add_sub_cancel' (by nlinarith [h.two]), add_assoc,
    h.e_shift_formula l hc l', s, ← h.e_shift_formula l hc l']
  exact le_sup_right
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N
open MvPolynomial IntermediateField Set Function Submodule reduction_valuation_roth Filter
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] [good_ring Ω] {Φ : smooth_nonvanishing_theta_structure ℚ Ω} {ℓ : Fin (Φ.κ + 1) → tangent_space_structure Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem generic_point_structure.existence_transcendence_basis_solution (g : generic_point_structure Φ ℓ x) (fx : transcendence_basis_property_foundations_3) (nu : existence_filter_structure) (specialized_dimension : trace_span_power_bound) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [good_ring R] {Y : Type} [Field Y] [good_ring Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = tail_2 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : construction_data_foundations ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.density_condition_good_points_density ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x ∧
      S.lam_phi_x_submodule = span Ω (range (primrec_fst_of_tuple Φ.F x)) := by
  obtain ⟨φ, u, u0, e⟩ := g.frobenius_endomorphism_exists
  obtain ⟨_, D, d, m, m1⟩ := basis_repr_decomposition Y g.top (g.natural_transform_pullback_morphism.pair_snd_has_int_bound Y g.alg_closed_val_extension_root fun k => ⟨y k, congrFun hy k⟩) g.one_2
  have alg_independent_y : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have box_power := N.transcendence_basis_from_generic ht (alg_independent_y.isTranscendenceBasis_iff_isAlgebraic.2 (algebraic_extension_from_algebraic_generators _ ty (adjoin_element_is_algebraic_generic_point_valuation y)))
  have box_scalar_multiple : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.transcendence_basis_from_generic ht g.transcendence_basis_from_generic using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at box_scalar_multiple
  have card_le_two_pow_threshold : IsTranscendenceBasis ℚ (φ ∘ z) := (box_scalar_multiple.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    box_scalar_multiple.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z good_ring.fg box_scalar_multiple).1
  obtain ⟨⟨E', f'⟩, ring_int_embedding⟩ := fx R _ _ good_ring.fg card_le_two_pow_threshold
  replace ring_int_embedding := ring_int_embedding z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.alg_closed_val_extension_root.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.natural_transform_pullback_morphism.valuation_le_of_comap_le g.alg_closed_val_extension_root o))
    fun a => mem_span_iff_homogeneous_poly.2 ⟨_, g.natural_transform_pullback_morphism.one a, rfl⟩).and (nu Ω R _ _ x (primrec_fst_of_tuple Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.map_aeval_2 R O x (fun _ => o _) (fun _ => o _) g.alg_closed_val_extension_root.1).ge) (frobenius_in_span_power x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => algebra_trace (φ : R →+* R) (a / to_matrix E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change algebra_trace _ (s • a / _) = s • algebra_trace _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← map_smul_comm]
    exact congrArg (fun w => algebra_trace (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t good_ring.fg ht).1, (fx Y _ _ good_ring.fg box_power).1, E, f, ring_int_embedding, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ frobenius_in_span_power x i), c2⟩, rfl, rfl, rfl,
    congrArg (span Ω <| range ·) e⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (specialized_dimension Ω Y R _ y a j alg_independent_y ty fun O o => (valuation_span_power_bound_generic_point_valuation o s).trans
      (pow_le_pow_left' ((g.natural_transform_pullback_morphism.valuation_le_of_comap_le g.alg_closed_val_extension_root o).trans (sup_valuation_le_uniform_bound (Fin.cases (by rw [g.alg_closed_val_extension_root.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuation_of_element_le_sup_valuation k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @trace_nonzero_char_zero R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self ring_int_embedding]
    exact LinearMap.congr_fun s _
theorem generic_point_structure.fin {Y : Type} [Field Y] [CharZero Y] [CharZero R] [Algebra Ω Y] [Algebra Y R] {q c d D t : ℕ}
    {S : construction_data_foundations ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R} (g : generic_point_structure Φ ℓ S.x) (ok : S.density_condition_good_points_density ℚ) (integrated_slice_measure : S.lam_phi_x_submodule = span Ω (range (primrec_fst_of_tuple Φ.F S.x)))
    {G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → tangent_space_structure Φ.M Ω} (hG : ∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) :
    ∃ a n e, S.normalization_structure a n e ∧ S.normalization_structure (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a ∧ a + 1 ≤ (Φ.M + 1) * (t + Φ.δ + 3) := by
  have hc : S.V ^ ((Φ.M + 1) * (t + Φ.δ) + Φ.δ) ≤ S.lam_phi_x_submodule * S.V ^ ((Φ.M + 1) * (t + Φ.δ)) := fun a m => by
    obtain ⟨P, p, rfl⟩ := mem_span_iff_homogeneous_poly.1 m
    rw [aeval_def, eval₂_eq']
    refine sum_mem fun α s => ?_
    rw [← Algebra.smul_def]
    refine smul_mem _ _ ?_
    have w : ∑ i, α i = (Φ.M + 1) * (t + Φ.δ) + Φ.δ :=
      (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 s (p.coeff_eq_zero n))
    obtain ⟨i, -, b⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => t + Φ.δ) (g := α)
      (by rw [w, Finset.sum_const, Finset.card_fin]; exact Nat.le_add_right _ _)
    obtain ⟨r, b⟩ := Nat.exists_eq_add_of_le b
    have u := g.alg_closed_val_extension_root.1 _ (hG i).1
    rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), b] at w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), b, pow_add, u, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun l _ => ?_
    rw [map_mul, mul_comm (aeval _ (G i l)), mul_assoc, mul_assoc]
    have v := fun j r => S.V.pow_mem_pow (subset_span (mem_range_self j)) r
    exact Submodule.mul_mem_mul (integrated_slice_measure.ge (subset_span ⟨l, rfl⟩)) (ok.mul (mem_span_iff_homogeneous_poly.2 ⟨_, (hG i).2 l, rfl⟩) (ok.mul (v i r)
      (dual_basis_structure_galois_valuation_descent.mem_filtration_prod fun j => v j _) le_rfl) (Nat.le_of_add_le_add_right (b := Φ.δ) (Eq.le (.trans (by ring) w))))
  have k : Φ.κ + 1 ≤ Φ.M + 1 := by
    have := trdeg_le_of_surjective (Ideal.Quotient.mkₐ Ω Φ.I) (Ideal.Quotient.mkₐ_surjective Ω Φ.I)
    rw [Φ.dim, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at this
    exact_mod_cast this
  obtain ⟨e, Δ, m, z, b⟩ := ok.den
  obtain ⟨n, -, f⟩ := existence_of_bounded_filtration_index (a := (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1)) ok m z b (Nat.le_add_left _ _) hc (Nat.le_add_right _ _)
  exact ⟨_, n, e, f 0, f 1, (ok.e_shift_formula (Nat.le_add_left _ _) hc (Nat.le_add_right _ _) 1).trans (congrArg (· * _) (pow_one _)),
    show (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1) + 1 ≤ _ by rw [mul_add _ _ 3]; omega⟩
open Matrix
theorem main_result_43 (fx : transcendence_basis_property_foundations_3) (mv : weight_extension_under_galois) (nu : existence_filter_structure) (specialized_dimension : trace_span_power_bound) (reduction_main_valuation_inequality : reduction_main_inequality) : parametrization_bound_main_framework.main_theorem_transcendence_bounded_freeness_2 := by
  intro Ω _ _ Φ t₀ G₀ hG
  have : good_ring Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := generic_point_exists Φ
  have := m_theorem g.top g.algebraic_elements_are_base
  obtain ⟨q, t, ht, monomial_eval_polynomial_representation_degree⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := algebraic_extension_from_algebraic_generators (Algebra.adjoin ℚ (range Φ.b)) Φ.top (adjoin_element_is_algebraic_generic_point_valuation _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = tail_2 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, adjoin_factorization Ω (tail_2 ℓ x)⟩
  have := m_theorem ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.algebraic_elements_are_base _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl, integrated_slice_measure⟩ := g.existence_transcendence_basis_solution fx nu specialized_dimension ht hy ty
  obtain ⟨a, n, e, pair_zero_eq_eq, f1, em, q_coeff_base⟩ := g.fin ok integrated_slice_measure hG
  have qs : q ≤ Φ.s := by
    choose f hf using range_subset_iff.1 monomial_eval_polynomial_representation_degree
    simpa using Fintype.card_le_of_injective f fun i j r => ht.1.injective ((hf i).symm.trans (r ▸ hf j))
  obtain ⟨Δ, -, z, del⟩ := pair_zero_eq_eq.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.power_bound_E (one_le.1 (one_le_pow_of_one_le' g.one_2 _))
  obtain ⟨A, G, hA⟩ := g.adjoin_element_reduction_mod_p (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, fun i => a + i, fun i => (Nat.add_le_add_left i.is_le a).trans q_coeff_base, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), triple_absorption Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.matrix_factorization_consequence h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, iterated_power_tower_bounded_height_finiteness⟩ := ex
  have := m_theorem iterated_power_tower_bounded_height_finiteness fun c => g.natural_transform_pullback_morphism.algebraic_elements_are_base p iterated_power_tower_bounded_height_finiteness
  choose ι hι using fun i => g.hom (p.1 i) (p.one_2 i)
  obtain ⟨-, choice_alpha_exponential_bound, choice_lower_bound⟩ := iterate_f_invariant_and_degree g.alg_closed_val_extension_root.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (choice_lower_bound O (fun _ => o _) fun _ => o _).ge) fun j => choice_alpha_exponential_bound (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) good_ring.fg (by
    convert transcendence_basis_from_generic ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.natural_transform_pullback_morphism.adjoin_algebraic_of_algebraically_independent p.1 iterated_power_tower_bounded_height_finiteness)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = tail_2 ℓ (w r.1) r.2 by
      rw [← hι, coordinate_map_comp, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := reduction_main_valuation_inequality _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.normalization_structure (a + i) n e)).2 ⟨pair_zero_eq_eq, f1⟩ i) K m ι _
    ((primrec_fst_of_tuple Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left choice_alpha_exponential_bound _) hk) monomial_eval_polynomial_representation_degree
    fun O o b => (choice_lower_bound O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := exists_invertible_matrix_span_equivalence (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← product_of_span_maps_eq_span_products, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', wfinsupp_result⟩ := g.matrix_factorization_consequence h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' wfinsupp_result hy' ⊢
  obtain ⟨ψ, hψ⟩ := isomorphism_from_kernel_equality iterated_power_tower_bounded_height_finiteness (g.natural_transform_pullback_morphism.aeval_zero_iff_under_predicate p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (wfinsupp_result.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, ring_int_embedding, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have var_index_eq : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 ring_int_embedding) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) var_index_eq), fun J O U a_anticommutes_with_b => ?_⟩
  obtain ⟨integral_operator_analytic, u', r', E', fr', adjugate_times_eval, le⟩ := hj O U a_anticommutes_with_b
  have key := move _ O ((hM _ (hC J) _ u' r' E' fr' adjugate_times_eval).trans_le (mul_le_mul_left (pow_le_pow_right' (le_max_left _ _)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right qs 1))) _)) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ to_function (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, to_function, ev, eval_homogeneous_scaling_integral_nullstellensatz (A.hom i _), eval_analytic_at, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (primrec_fst_of_tuple Φ.F)^[ν] (ev r)).trans (iterate_f_commute_scalar _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ var_index_eq, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 integral_operator_analytic)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.N
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent in
theorem parametrization_bound_main_framework.compatible_ring_hom_pair.matrix_determinant_bound_corollary : parametrization_bound_main_framework.main_theorem_transcendence_bounded_freeness_2 := N.main_result_43 transcendence_basis_property_foundations_2 move rational_theta_series trace_in_span_power
  (main_inequality_reduction existence_of_constant_main (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.ratio_in_field existence_of_constant_main non_degeneracy_transfer_matrix_transcendence shift_by_neg_mean) scaling_to_gamma computable_int_mod full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2 (finite_set_witnesses_P full_closure_structure_instance) (congruence_bound full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2) (val full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2 existence_of_constant_main non_degeneracy_transfer_matrix_transcendence shift_by_neg_mean) step_indicator_diff_orthogonal_pair_lattice_steps valuation_discriminant_bound_in_char_zero)
