import Proofs.valuation_approximation_transfer_3
import Proofs.valuation_filter_convergence
import Proofs.valuation_subring_restriction

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def open_cover_compatible_family (T : Set (derivation_setup m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [transcendence_cone_data k M]
  (P : Fin m → place_type_measure_minkowski_constructions k M) (x y : M), genus_2 k M = g → Function.Injective P → full_reduction_structure_axioms N P x y G a b →
    ∃ σ ∈ T, σ.compatibility_condition_extension_data_boundedness k (Set.range fun j => (P j).1.valuationSubring)

variable (h : condition_level_7_with_reduce)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem cast_succ_2 (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.finite_cover_val_subring K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [transcendence_cone_data K L] [Field M] [Algebra k M] [transcendence_cone_data k M] {x y : L} {x' y' : M}
  {P : Fin m → place_type_measure_minkowski_constructions k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (deg_lex_monomial_order : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : full_reduction_structure_axioms N P x' y' (G.map (mapRingHom ψ)) a b) : genus_2 k M ≤ genus_2 K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : lifted_valuation L W) (e : ResidueField W ≃+* k)
    (e' : V.residue_field_of_lift ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ relevant_valuations_set W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.subgroup_map (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.subgroup_map (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := cast_succ_2 h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := deg_lex_monomial_order.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, eval_mv_poly_map, he, coroot_commutes_with_other_e, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (deg_lex_monomial_order.map _) top
    (by rw [aeval_aeval_map_ring_hom, eval_bivariate_map_commute]; rw [aeval_aeval_map_ring_hom] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, deg_lex_monomial_order.natDegree_map])
    (by rw [aeval_aeval_map_ring_hom, eval_bivariate_map_commute, RingHom.comp_assoc, c, ← aeval_aeval_map_ring_hom]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ relevant_valuations_set W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, coroot_commutes_with_other_e, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.subgroup_map (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← coroot_commutes_with_other_e, ← V.extend_valuation_algebra_map]
  rw [V.red_sub hx m, V.red_sub hy m, map_sub, map_sub, ex, eval_mv_poly_map, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k M] in
theorem filter_indices_by_bool {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : lifted_valuation L W}
    (hV : relevant_valuations_set W f = {V}) (e : ResidueField W ≃+* k) (e' : V.residue_field_of_lift ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → place_type_measure_minkowski_constructions K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ center_subring W f (core_K_indexed W (Q j)) ∧ (Q j).1 (u j) < 1)
    (frame_derivative_formula : ∀ j, v j ∈ center_subring W f (core_K_indexed W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : place_type_measure_minkowski_constructions k M), P'.1 (e' (V.subgroup_map (u j))) < 1 → P'.1 (e' (V.subgroup_map (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ tower_solution.center_subring ⟨V, P⟩ f = center_subring W f (core_K_indexed W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, tower_solution.center_subring ⟨V, p⟩ f = center_subring W f (core_K_indexed W (Q j)) → z ∈ center_subring W f (core_K_indexed W (Q j)) ∧ (Q j).1 z < 1 →
      (restriction_of_valuation_subring e e' he p).1 (e' (V.subgroup_map z)) < 1 := fun j p z l hz => by
    rw [restriction_eval_on_image]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.valuation_subring_set K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).residue_map_eq_zero_iff hz.2.le).2 hz.2]; simp
  have key : ∀ j p, tower_solution.center_subring ⟨V, p⟩ f = center_subring W f (core_K_indexed W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (frame_derivative_formula j)), restriction_eval_on_image]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.efficient_chart_covering K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem algebra_is_smooth (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) (hΔ : ∀ b, ∀ c ∈ Δ.torsor_construction b, c.coprime_condition ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.torsor_construction b, c.coprime_condition R := by
  have : ∀ c : reduction_problem_data K L m, ∃ s : Finset K, c.coprime_condition ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.coprime_condition R := by
    intro c
    by_cases hc : c.coprime_condition ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.lift_to_QD K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.lift_to_QD K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.torsor_construction b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem finite_valuation_subring_cover_valuation_restriction_approximation_transfer (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (deg_lex_monomial_order : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (derivation_setup m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → open_cover_compatible_family g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → open_cover_compatible_family g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [open_cover_compatible_family, not_forall] at z
  obtain ⟨h_iso_2, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := transcendental_finite_dimensional_valuation_derivation_degree μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := number_field_finite_subset_range (G.map (mapRingHom A.subtype))
    (by rw [deg_lex_monomial_order.natDegree_map, ← deg_lex_monomial_order.natDegree_map (mapRingHom h_iso_2), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ deg_lex_monomial_order tr top root μ₀
  choose Q hx hy using fun j => chart_hom_existence (a := (a j : K)) (b := (b j : K)) top tr (deg_lex_monomial_order.map _)
    (by rw [deg_lex_monomial_order.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (valuation_ball_uniqueness (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (valuation_ball_uniqueness (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := transcendental_finite_dimensional_valuation_derivation_degree tr
  obtain ⟨d, d1⟩ := existence_of_derivation_sending_transcendental_to_one tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.opaque_main_result_6 K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := algebra_is_smooth h Δ (h.eval_poly_ring_hom K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.smooth_proper_covering_family_exists K L m Q d Δ s inj (by omega) d0 good
  have F := integral_closure_is_integral_valuation_restriction_approximation_transfer A
  obtain ⟨σ, h_sigma_in_tepq, h_prime_order, H⟩ := (F.witt_bilinear_form B.ρ j).and <| (F.transcendental_filter_subset h good.tr tr).and <|
    (eventually_all.2 fun i => F.center_subring h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.center_subring h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, h_sigma_in_tepq⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => h_prime_order (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ h_cont_diff_residual h_sigma_isometry M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h h_cont_diff_residual deg_lex_monomial_order tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ h_sigma_isometry)
  have hf : relevant_valuations_set W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.eval_poly_ring_hom K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine map_3 e e' he Φ (filter_indices_by_bool h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
