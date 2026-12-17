import Proofs.valuation_subalgebra_property
import Proofs.derivative_valuation_submodule
import Proofs.homogeneous_generation
import Proofs.derivation_adjoin_valuation
import Proofs.divisibility_composition
import Proofs.prime_ideal_properties

set_option autoImplicit false
namespace ideal_saturation_main_theorems.G
open MvPolynomial hiding funext
open ideal_saturation_main_theorems.B.approximation_hypotheses_valuation_definitions transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J ideal_saturation_main_theorems.valuation_ring_ideal_equivalence
namespace gl_lift_valuation_cover
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem hermitian_norm (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (one_valuation.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem successor_via {x : Fin N → R} (l : Fin N) {f : exponential_map_posdef N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, derivation_adjoin_and_valuation_subring.successor_via _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ modular_action_structure K x O) :
    ∃ f g : exponential_map_posdef N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, residual_vector, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [successor_via l hf, successor_via l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := one_valuation.2 ⟨div_ne_zero residual_vector x0, m l', by rw [inv_div]; exact m' l⟩
  rw [successor_via l hg, ← div_mul_div_cancel₀ (pow_ne_zero k residual_vector), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem color_weight_function {c : ℕ} {J : Type} {G : J → exponential_map_posdef N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (term_one_x : z l = 1) (h_eval_g_is_zero : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (h_z_in_v_2 : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (det_update_col_def G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : exponential_map_posdef N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (wronskian_2x2 D u) ≤ V.valuation (wronskian_2x2 D fun k => z (S k)) := bound D fun i => by
  have k := valuation_of_eval_in_submodule D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) h_z_in_v_2 (fun i => G (ι i)) κ (fun i => h_eval_g_is_zero _) δ
    (M := Submodule.span V (Set.range fun k => adjugate_times_eval D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, term_one_x, show adjugate_times_eval D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : exponential_map_posdef N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) h_z_in_v_2
  rw [e]
  exact isomorphic_extension_criterion D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (one_valuation.1 b).2.2 (k f) (k g)
theorem gt_implies_trivial_gt {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.analytic_extension_into_cone D m g) : derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end gl_lift_valuation_cover
open gl_lift_valuation_cover in
theorem main_implication_chain_valuation_subalgebra_implications : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property := by
  intro o loc_additive N n K R _ _ _ _ x y D O ⟨d, I, sum_is_type_fn, cut, d_dx2⟩ G_composition hO
  have m₀ : entropy_axioms_full n d 0 0 I := ⟨cut, sum_is_type_fn.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (sum_is_type_fn.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.homogeneous_generation_property.fg_implies_finite_span I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨h_proj_onto_lie, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.homogeneous_generation_property.gen_prime_and_generation o.toextended_hypotheses_bundle.toambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer.toauxiliary_data_spectral_sl2_analytic.todiophantine_full_statement_extends_hypotheses.todiophantine_hypotheses o.unit_ratio_nonvanishing m₀ g1 fun f p => B.homogeneous_generation_property.bound_span ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.f_is_additive N n K _).2 sum_is_type_fn).2.2 inferInstance
  have bounded_nat_quantifier_transfer : x ≠ 0 := fun z => (ideal_saturation_main_theorems.W.ideal_theory_prime_homogeneous.bounded_product_transfer o.sat m₀).2.2 ⟨0, by omega⟩
    ((d_dx2.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, entry_in_O⟩, h4⟩ := loc_additive N K R x O bounded_nat_quantifier_transfer hO
  have choose_good_lift := (h4 l x0).1 entry_in_O
  have power_bound_formula : ∀ a, a ∈ modular_action_structure K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have nested_aeval_evaluation_map : ∀ j, aeval x (G j) = 0 := fun j => (d_dx2.1 _ _ (hd j)).1 (g1 j).1
  have term_one_x : (fun j => x j / x l) l = 1 := div_self x0
  have h_eval_g_is_zero : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [successor_via l (hd j), nested_aeval_evaluation_map, zero_div]
  obtain ⟨S, ι, κ, valuation_subring_from_family, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (det_update_col_def G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := zmod_matrix_is_integer_lift (algebraMap K R) hO entry_in_O
    obtain ⟨S, ι, κ, -, u, r⟩ := o.local_ring_unit_property_2 N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans term_one_x)) fun j => Subtype.ext ((e _).trans (h_eval_g_is_zero j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := derivation_adjoin_and_valuation_subring.lift_fraction_ring (top_le_iff.1 (d_dx2.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have filter_bilinear_form_step : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.h_subalgebra_smooth N _ d K R _ G x l hd sc'
    ⟨bounded_nat_quantifier_transfer, fun f k h => (SetLike.ext_iff.1 h_proj_onto_lie f).trans (d_dx2.1 f k h)⟩ x0
  have exponential_growth_bounds_4 := o.valuation_transfer_6 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have A_j_le_F : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : exponential_map_posdef N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 choose_good_lift)
  have coordinate_cell : ∀ a : R, (∀ O' : ValuationSubring R, modular_action_structure K x O ⊆ O' → a ∈ O') → a ∈ modular_action_structure K x O := fun a h => by
    obtain ⟨a, upper_half_digit, s, ms, u, rfl⟩ := gl_lift_valuation_cover.hermitian_norm (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 entry_in_O m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((A_j_le_F _).2 ⟨f, rfl⟩)).1 ((hW _ ((A_j_le_F _).2 ⟨g, rfl⟩)).2 u)
    exact (power_bound_formula _).2 (mul_mem (AB upper_half_digit) ((dom s (AB ms)).2 u))
  have δ0 := (one_valuation.1 valuation_subring_from_family).1
  have product_triple_homomorphism : (wronskian_2x2 D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := color_weight_function D term_one_x h_eval_g_is_zero r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (one_valuation.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, index_three, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, integer_valued_index_function⟩ := (A_j_le_F _).1 a.2
        obtain ⟨g, eg⟩ := (A_j_le_F _).1 b.2
        refine ⟨f, g, one_valuation.2 ⟨fun z => nonZeroDivisors.ne_zero index_three (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [integer_valued_index_function, eg]
        exact e.symm
    have aeval_ring_hom_transcendence_composite_result : wronskian_2x2 D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (G_composition.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, aeval_ring_hom_transcendence_composite_result, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (power_bound_formula _).2 (choose_good_lift _), product_triple_homomorphism, fun u hu => color_weight_function D term_one_x h_eval_g_is_zero r O hO entry_in_O valuation_subring_from_family u fun i => rep x0 entry_in_O (hu i)⟩,
    fun M g m_theorem => coordinate_cell _ fun W hW => (valuation_le_power_iff_div_in_ring product_triple_homomorphism M).1 ?_⟩, coordinate_cell⟩
  have global_growth_estimate : ∀ a ∈ B, a ∈ W := fun a m => hW ((power_bound_formula a).2 m)
  have ab_det_eval := AB ((A_j_le_F _).2 ⟨det_update_col_def G ι κ, rfl⟩)
  have h_val_eq_one : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (det_update_col_def G ι κ)) = 1 := one_valuation.2 ⟨δ0, global_growth_estimate _ ab_det_eval, global_growth_estimate _ ((dom _ ab_det_eval).2 valuation_subring_from_family)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at h_val_eq_one
  have h_tangent_struct : derivation_approximation_framework.tangent_space_structure (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ homogeneous_valuation_membership.sqrt_expression_nr n) := by
    have := homogeneous_valuation_membership.G_composition (homogeneous_valuation_membership.sqrt_expression_nr n) G_composition
    rwa [show y ∘ homogeneous_valuation_membership.sqrt_expression_nr n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.valuation_bound_adjoin N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨bounded_nat_quantifier_transfer, nested_aeval_evaluation_map⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (d_dx2.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_tangent_struct (homogeneous_valuation_membership.gt_implies_trivial_gt (homogeneous_valuation_membership.sqrt_expression_nr n) (gl_lift_valuation_cover.gt_implies_trivial_gt m_theorem)) W
    (fun a => global_growth_estimate _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => global_growth_estimate _ (choose_good_lift j), h_val_eq_one⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end ideal_saturation_main_theorems.G
