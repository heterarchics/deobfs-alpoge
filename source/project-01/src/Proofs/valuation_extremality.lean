import Proofs.transcendence_witness
import Proofs.separability_adjoin_lifts
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.aeval_adjoin_separability
open MvPolynomial Set
open Filter hiding map
open derivation_frame_existence.primcodable_structure (Val scaled_val_at_bound polynomial_data_structure local_solution_data_group_action_analytic_solution)
theorem binary_combination {K L ι : Type} [Field K] [Field L] (φ : K →+* L) (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem valuation_extremality_implies_polynomial_growth_approximation (wd : derivation_frame_existence.primcodable_structure.bounded_coefficient_characterization) (grw : transcendence_main_conjectures.valuation_extension_and_approximation) (irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals) (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures) : transcendence_main_conjectures.implies_approximation_transcendence_main_conjectures := by
  intro k K _ _ _ _ _ φ ι _ y s r η m f e top alg ⟨η', q, χ, A, B, i, D, top', G_composition, join_adjoin_refinement, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := G_composition.tb.isAlgebraic
  obtain ⟨T, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := ((eventually_all.2 fun o => isomorphic_extension_criterion (top.ge (IntermediateField.mem_top (x := η' o)))).and ((eventually_all.2 fun o =>
    isomorphic_extension_criterion (top'.ge (IntermediateField.mem_top (x := η o)))).and (eventually_all.2 fun j => primrec_mod_three G_composition.dual (Algebra.IsAlgebraic.isAlgebraic (η (.inr j)))))).exists
  have cf := (coeffs_union_of_finset k K φ ι y).2 (Option (Fin r)) |>.2 e alg
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ.comp (algebraMap k K) := ⟨_, rfl⟩
  change ∀ᶠ n in atTop, polynomially_bounded_transcendence_valuation_bounds n (Sum.elim (φ.comp (algebraMap k K) ∘ y) (pre (φ.comp (algebraMap k K) ∘ e) n)) (φ ∘ η) m (φ f)
  rw [← hψ] at cf ⊢
  have qq : ∀ {σ : Type} [Fintype σ] {x : σ → K} {t : K}, (∃ P Q : MvPolynomial σ ℤ, aeval x P ≠ 0 ∧ aeval x Q = aeval x P * t) → ∀ᶠ n in atTop, scaled_val_at_bound n (φ ∘ x) (φ t) :=
    fun ⟨P, Q, a, b⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n h => ⟨_, (map_ne_zero φ).2 a, ⟨P, h.1, binary_combination φ _ P⟩, Q, h.2, by rw [binary_combination, b, map_mul]⟩
  have rr : ∀ j, ∀ᶠ n in atTop, ∃ v : T → K, local_solution_data_group_action_analytic_solution n (φ ∘ cast_to_complex T (η' ∘ some)) (φ (η (.inr j))) (φ ∘ Sum.elim v (D · (η (.inr j)))) := fun j => by
    obtain ⟨R, v, a, b, c⟩ := bound_on_bind_one_pow_height_bound_parameters j
    refine (wd _ R 0).2.1.mono fun n h => ⟨v, R, h, ?_⟩
    rw [show (fun o : Option _ => o.elim (φ (η (.inr j))) (φ ∘ cast_to_complex T (η' ∘ some))) = φ ∘ fun o : Option _ => o.elim (η (.inr j)) (cast_to_complex T (η' ∘ some)) from
      _root_.funext fun o => by cases o <;> rfl]
    simp only [binary_combination]
    exact ⟨by rw [a, map_zero], (map_ne_zero φ).2 b, fun o => by rw [Function.comp_apply, ← map_mul, ← map_add, c, map_zero]⟩
  have enumerate_c_and_d : ∀ c, ∀ᶠ n in atTop, polynomial_data_structure n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ c) := fun c => (((grw k ι y c).2 e).2 (alg.isAlgebraic c)).mono fun n ⟨a, a0, v, z⟩ => by
    rw [show Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n) = ψ ∘ Sum.elim y (pre e n) from (Sum.comp_elim ψ _ _).symm]
    exact ⟨ψ ∘ a, fun o => a0 (_root_.funext fun l => (map_eq_zero ψ).1 (congrFun o l)), fun l => (v l).imp fun P p => ⟨p.1, (binary_combination ψ _ P).trans (congrArg ψ p.2)⟩,
      by simpa only [map_sum, map_mul, map_pow, map_zero, Function.comp_apply] using congrArg ψ z⟩
  have ev : ∀ P, eval (φ ∘ η') (map ψ P) = φ (aeval η' P) := fun P => by rw [eval_map, aeval_def, eval₂_comp_left, hψ]
  have ir : Irreducible (map ψ χ) := by
    let _ := ψ.toAlgebra
    exact ((irreducibility_preservation_instance k ℂ _).1 ‹_› χ).2 join_adjoin_refinement
  filter_upwards [eventually_ge_atTop T.card, enumerate_c_and_d 0, T.eventually_all.2 fun c _ => enumerate_c_and_d c, eventually_all.2 fun o => enumerate_c_and_d (q o), eventually_all.2 fun o => qq (t1 o),
    eventually_all.2 fun o => qq (t2 o), eventually_all.2 rr, cf χ, cf A, cf B] with n l a0 a1 a2 field_extension_valuation_closure existence_of_t_and_pi r1 c1 c2 matrix_divisibility_implies_subspace_preservation
  obtain ⟨a, u, e1, e2⟩ := pad_prefix T l
  have g := fun (σ : Type) [Fintype σ] (x : σ → K) t => (grw ℂ _ (φ ∘ cast_to_complex T x) t).1 _ (Sum.elim (ψ ∘ a) (φ ∘ x)) (u.sumMap (.refl σ)) n n le_rfl
    (_root_.funext (Sum.forall.2 ⟨fun t => (congrArg ψ (e1 t)).trans (by rw [hψ]; rfl), fun _ => rfl⟩))
  refine ⟨ψ ∘ a, φ ∘ η', ψ ∘ q, map ψ χ, map ψ A, map ψ B, i, fun i j => φ (D i (η (.inr j))), fun l => (e2 l).elim (fun o => by rw [Function.comp_apply, o]; exact a0) (a1 _),
    fun o => ⟨a2 o, (g _ η _).2.1 (field_extension_valuation_closure o)⟩, fun o => (g _ η' _).2.1 (existence_of_t_and_pi o), c1, c2, matrix_divisibility_implies_subspace_preservation, ir, by rw [ev, h1, map_zero], by rw [← map_eval, h2, map_zero],
    by rw [pderiv_map, ← map_eval]; exact (map_ne_zero ψ).2 h3, by rw [← map_eval]; exact (map_ne_zero ψ).2 h4, (congrArg ψ h5).trans (map_zero ψ), fun j => ?_, ?_⟩
  · obtain ⟨v, h⟩ := r1 j
    obtain ⟨w, b, h⟩ := (g _ (η' ∘ some) _).2.2.2 _ h
    refine ⟨w ∘ .inl, ?_⟩
    rw [show Sum.elim (w ∘ .inl) (fun i => φ (D i (η (.inr j)))) = w from _root_.funext (Sum.forall.2 ⟨fun _ => rfl, fun i => (congrFun b (.inr i)).symm⟩)]
    exact h
  · rw [ev, ev, reduction_coordinate_height_dichotomy, map_mul, map_mul, map_mul, map_pow, transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2, φ.map_det]
    rfl
end transcendence_main_conjectures.aeval_adjoin_separability
