import Proofs.discriminant_decomposition
import Proofs.iterated_ackermann_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.iterated_bound_algebraicity.V
open IntermediateField GT reduction_valuation_roth Set derivation_approximation_framework derivation_approximation_framework.discriminant_field_independence
open transcendence_main_conjectures.W (iterated_ack bounded_by_m)
open Fintype (card)
theorem exists_maximal_set_with_growth_property {τ : Type} [Fintype τ] (p : ℕ → Set τ → Prop) (h : ∀ i, p i ∅) : ∃ i ≤ card τ, ∃ A, p (i + 1) A ∧ ∀ a ∉ A, ¬ p i (insert a A) := by
  by_contra! q
  have : ∀ j ≤ card τ + 1, ∃ A : Set τ, A.ncard = j ∧ p (card τ + 1 - j) A := fun j l => by
    induction j with
    | zero => exact ⟨∅, ncard_empty _, h _⟩
    | succ j ih =>
      obtain ⟨A, e, a⟩ := ih (by omega)
      obtain ⟨b, n, c⟩ := q (card τ - j) (by omega) A (by rwa [show card τ - j + 1 = card τ + 1 - j by omega])
      exact ⟨_, by rw [ncard_insert_of_notMem n, e], by rwa [Nat.add_sub_add_right]⟩
  obtain ⟨A, e, -⟩ := this _ le_rfl
  have := ncard_le_card A
  rw [Nat.card_eq_fintype_card] at this
  omega
def iterate_99 (C : ℕ → ℕ) (m c N : ℕ) : ℕ := ((C N + 1) * m + m + (c * (C N + 1) + c)) * N
theorem iterated_bound_function_increasing (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N : ℕ) : N ≤ iterate_99 C m c N := Nat.le_mul_of_pos_left _ (by omega)
theorem A_iterate_increasing (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N i : ℕ) : N ≤ (iterate_99 C m c)^[i] N := Function.id_le_iterate_of_id_le (iterated_bound_function_increasing C h c) i N
theorem word_map_in_power {P D V : ℕ → ℕ} (hP : ∀ s, P s ≤ iterated_ack 6 (100 ^ 1) s) (hD : ∀ s, D s ≤ iterated_ack 6 (100 ^ 1) s) (hV : ∀ s, V s ≤ iterated_ack 6 (100 ^ 1) s) {s q d m r i : ℕ} (h : q + d ≤ s) (m0 : 0 < m) (hm : m ≤ 2 ^ 2 ^ (d + 14))
    (hr : r ≤ D (s + m)) (hi : i ≤ q) : (iterate_99 (fun N => V (P (N * N) + P (N * N) * D (P (N * N) + N))) m ((s + q + 1) * m))^[i + 1] (s + m + (s + q + 1) * m + r + 4) * r ≤ iterated_ack 6 (100 ^ 3 * (s + 1)) s := by
  have a1 : bounded_by_m 6 4 s m := hm.trans (bounded_by_m.pow bounded_by_m.le_of_le_default (bounded_by_m.pow bounded_by_m.le_of_le_default (bounded_by_m.add bounded_by_m.le_of_le_R bounded_by_m.le_of_le_default)))
  have a2 : bounded_by_m 6 5 s (s + m) := bounded_by_m.add bounded_by_m.le_of_le_R a1
  have a3 : bounded_by_m 6 107 s (s + m + (s + q + 1) * m + r + 4) := bounded_by_m.step_succ (bounded_by_m.add (bounded_by_m.add a2 (bounded_by_m.mul (bounded_by_m.step_succ (bounded_by_m.add bounded_by_m.le_of_le_R bounded_by_m.le_of_le_R)) a1)).mono (hr.trans (bounded_by_m.ack_le_add_iter (hD _) a2)))
  generalize (s + q + 1) * m = c at a3 ⊢
  generalize e : iterate_99 _ m c = f
  have a_le_t_minus_invR_times_J_with_Q := fun i => e ▸ A_iterate_increasing _ m0 c (s + m + c + r + 4) i
  have ackermann_bound_by_A := bounded_by_m.ack_le_add_iter (bounded_by_m.circle_map_with_pole (k := 6) (j := 400) (fun i => f^[i] (s + m + c + r + 4)) (fun i => by
    have := a_le_t_minus_invR_times_J_with_Q i
    rw [Function.iterate_succ_apply']
    generalize f^[i] _ = N at this ⊢
    have box_power : bounded_by_m 6 101 N (P (N * N)) := bounded_by_m.ack_le_add_iter (hP _) (bounded_by_m.mul (j := 0) bounded_by_m.le_of_le_R bounded_by_m.le_of_le_R)
    have box_scalar_multiple : bounded_by_m 6 202 N (D (P (N * N) + N)) := bounded_by_m.ack_le_add_iter (hD _) (bounded_by_m.add box_power bounded_by_m.le_of_le_R)
    have card_le_two_pow_threshold : bounded_by_m 6 305 N (V (P (N * N) + P (N * N) * D (P (N * N) + N)) + 1) := bounded_by_m.step_succ (bounded_by_m.ack_le_add_iter (hV _) (bounded_by_m.add (j := 203) box_power.mono (bounded_by_m.mul box_power.mono box_scalar_multiple)))
    exact e ▸ (bounded_by_m.mul (bounded_by_m.add (bounded_by_m.add (bounded_by_m.mul card_le_two_pow_threshold bounded_by_m.le_of_le_R) bounded_by_m.le_of_le_R) (bounded_by_m.add (bounded_by_m.mul bounded_by_m.le_of_le_R card_le_two_pow_threshold) bounded_by_m.le_of_le_R)) bounded_by_m.le_of_le_R).mono) (i + 1)) a3
  exact (bounded_by_m.mul ackermann_bound_by_A (le_trans (by have := a_le_t_minus_invR_times_J_with_Q (i + 1); omega) ackermann_bound_by_A)).mono (by omega)
section
variable {F B L σ ι : Type} [Field F] [Field B] [Field L] [Algebra F B]
theorem rank_in_subset {U : Submodule F B} (f : U.FG) {r : ℕ} {ψ : Fin r → B} (li : LinearIndependent F ψ) (h : ∀ i, ψ i ∈ U) : r ≤ Module.finrank F U := by
  have := Module.Finite.iff_fg.2 f
  simpa using (LinearIndependent.of_comp U.subtype (v := fun i => (⟨ψ i, h i⟩ : U)) li).fintype_card_le_finrank
theorem binomial_poly_def {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {p : MvPolynomial σ F} {C : ℕ} (d : p.totalDegree ≤ C) : MvPolynomial.aeval u p ∈ U ^ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α a => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (pow_le_pow_right' (Submodule.one_le.2 h1) ((MvPolynomial.le_totalDegree a).trans d) ?_)
  rw [Finsupp.sum]
  induction α.support using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (h i) _) ih
theorem pi_coding (α : B →+* L) (O : ValuationSubring L) {a b : B} (h : (O.comap α).valuation a ≤ (O.comap α).valuation b) : O.valuation (α a) ≤ O.valuation (α b) :=
  let ⟨c, e⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h; (O.valuation_le_iff _ _).2 ⟨⟨α c, c.2⟩, (map_mul α _ _).symm.trans (congrArg α e)⟩
theorem mapped_sub {K' : Type} [Field K'] [Algebra K' L] (β : F →+* K') (α : B →+* L) (h : ∀ a, algebraMap K' L (β a) = α (algebraMap F B a)) {θ : B} :
    (adjoin F {θ} = ⊤ → ∀ x, α x ∈ adjoin K' {α θ}) ∧ ∀ (O : ValuationSubring L) χ, etale_coordinate_sections (O.comap α) θ χ → etale_coordinate_sections O (α θ) (χ.map β) := by
  have ev : ∀ (p : Polynomial F) (x : B), α (Polynomial.aeval x p) = Polynomial.aeval (α x) (p.map β) := fun p x => Polynomial.map_aeval_eq_aeval_map (RingHom.ext h) p x
  refine ⟨fun e x => (adjoin_le_subfield F {θ} (K := (adjoin K' {α θ}).toSubfield.comap α) (range_subset_iff.2 fun c => ?_) (singleton_subset_iff.2 (mem_adjoin_simple_self _ _))) (e.ge trivial),
    fun O χ ⟨a, b, c, d⟩ => ⟨a.map β, by rw [← ev, b, map_zero], fun n => by rw [Polynomial.coeff_map, h]; exact c n, ?_⟩⟩
  · exact show α _ ∈ adjoin K' {α θ} from h c ▸ IntermediateField.algebraMap_mem _ _
  · rw [Polynomial.derivative_map, ← ev, ← O.valuation.map_one, ← α.map_one]
    exact le_antisymm (pi_coding α O (d.trans (map_one _).symm).le) (pi_coding α O (d.trans (map_one _).symm).ge)
variable (F) in
def valuation_witness_condition [Fintype σ] [Fintype ι] (u : σ → B) (b : ι → B) (C : ℕ) : Prop := ∃ (p : MvPolynomial σ F) (θ φ : B) (χ : Polynomial (adjoin F (range u))), MvPolynomial.aeval u p ≠ 0 ∧ p.totalDegree ≤ C ∧
  adjoin (adjoin F (range u)) {θ} = ⊤ ∧ φ ≠ 0 ∧ ∀ O, Over F O → O.valuation φ * ht b O ≤ ht u O ^ C ∧ ((∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → etale_coordinate_sections O θ χ)
theorem derivation_valuation_product_estimate {Λ P Q : Type} [Algebra F L] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ}
    (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) {f v : Λ ⊕ Fin (c * C + c) → L} (v0 : ∀ l, v l ≠ 0) (h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = f l * v l)
    {G : L} {h : O.ValueGroup} (g1 : cone_small_valuation D O m G (h ^ c)) (g2 : ∀ q, cone_small_valuation D O m (G * x q) (h ^ c)) (eta2_over_eta3_cubed : ∀ π : _ → P, cone_small_valuation D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ O.valuation (v (.inr l))) : cone_small_valuation D O (C * m + m) (G ^ C * (∏ l, f l) * G) (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹ := by
  obtain ⟨u, hu, u0, exists_derivative_operator⟩ := height_attained x O
  have h1 : cone_small_valuation D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  choose f' hf' eval_shifted using h2
  have h3 : cone_small_valuation D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := pred_submodule_pow (o := o) le_rfl C (component_eval_map α ρ G (pred_submodule D m (h ^ c) F o) eta2_over_eta3_cubed C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, exists_derivative_operator, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine valuation_comap_monotone ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (v0 _))
    have := Finset.pow_card_le_prod Finset.univ (fun l => O.valuation (v (.inr l))) _ fun l _ => hb l
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => eval_shifted l, cancel_product_scaling _ _ _ u0 v0] at h4
theorem one_2 [Algebra F L] [Fintype σ] [Fintype ι] {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {b : ι → B} {C : ℕ} {f φ : B} (pair_zero_eq_encode_decode_state : f ≠ 0) (hf : f ∈ U ^ C) (phi_is_nonzero : φ ≠ 0)
    (α : B →ₐ[F] L) {O : ValuationSubring L} {w : Option σ → L} (e : ∀ a, w a = α (a.elim f⁻¹ u)) {b' : ι → L} (e' : ∀ i, α (b i) = b' i)
    (d : (O.comap (α : B →+* L)).valuation φ * ht b _ ≤ ht u _ ^ C) : (∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α f * v) ∧ O.valuation v = ht w O) ∧
      ∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α φ * v) ∧ ht b' O ≤ O.valuation v := by
  have m : ∀ a ∈ U ^ C, ∀ b ∈ U, a * b ∈ U ^ (C + 1) := fun a p b q => pow_succ U C ▸ Submodule.mul_mem_mul p q
  constructor
  · obtain ⟨v, fatou_component, v0, ev⟩ := height_attained w O
    refine ⟨v, v0, ?_, ev⟩
    rcases fatou_component with rfl | ⟨_ | a, rfl⟩
    · exact ⟨_, m _ hf _ h1, by rw [map_mul, map_one]⟩
    · exact ⟨_, Submodule.pow_mem_pow _ h1 _, by rw [e, ← map_mul, one_pow]; exact congrArg α (mul_inv_cancel₀ pair_zero_eq_encode_decode_state).symm⟩
    · exact ⟨_, m _ hf _ (h a), by rw [map_mul, e]; rfl⟩
  · obtain ⟨v, fatou_component, v0, ev⟩ := height_attained u (O.comap (α : B →+* L))
    have q : ∀ a, (O.comap (α : B →+* L)).valuation a ≤ ht b _ → O.valuation (α a) ≤ O.valuation (α (v ^ C / φ)) := fun a q => pi_coding (α : B →+* L) O (by
      rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 phi_is_nonzero), map_pow, ev, mul_comm]
      exact (mul_le_mul' le_rfl q).trans d)
    refine ⟨α (v ^ C / φ), (map_ne_zero α).2 (div_ne_zero (pow_ne_zero _ v0) phi_is_nonzero), ⟨_, m _ (Submodule.pow_mem_pow _ (show v ∈ U from ?_) _) _ h1, by rw [← map_mul, mul_div_cancel₀ _ phi_is_nonzero, mul_one]⟩,
      ht_monotone_in_diameter (by simpa using q 1 ((map_one _).trans_le (height_one_le_derivation_approximation_framework _ _))) fun i => e' i ▸ q _ (valuation_le_height _ _ i)⟩
    rcases fatou_component with rfl | ⟨a, rfl⟩
    exacts [h1, h a]
end
set_option maxHeartbeats 400000 in
theorem rank_bound_induction (hP : steinberg_definition) (hD : height_property_from_product_bound) (hC : matrix_rank_condition) {F Ω R B σ₀ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Fintype σ₀] (cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated Ω R) (ge : algebraic_elements_in_bottom Ω R) {r : ℕ} {ψ : Fin r → R} (bi : psi_conditions Ω ψ)
    {m l s C : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : derivation_extension_data j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) {u : σ₀ → B}
    (hu : ∀ i, ∃ π : Equiv.Perm _, single_element ψ (j ∘ π) / single_element ψ j = u i) (make_tuple : valuation_witness_condition F u (algebraMap Ω B ∘ b) C) :
    universal_embedding_property F Ω R (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → tangent_space_structure z D → (∀ π : Equiv.Perm _, full_diophantine_data D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • single_element ψ (ι ∘ π))) → transcendence_basis_derivation_property F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  intro L _ _ _ _ ι h_reindex_indep σ _ _ z D g degree_bound_s teichmuller_rep_eval hg
  obtain ⟨ring_int_embedding, -⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi _ B j pj
  obtain ⟨p, θ, φ, χ, pair_zero_eq_encode_decode_state, dp, h_remaining_7, phi_is_nonzero, make_tuple⟩ := make_tuple
  have h1 : (1 : B) ∈ Submodule.span F (range fun π : Equiv.Perm (Fin s × Fin r) => single_element ψ (j ∘ π) / single_element ψ j) := Submodule.subset_span ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self ring_int_embedding]⟩
  have h2 := fun i => Submodule.subset_span (R := F) (mem_range.2 (hu i))
  have le : adjoin F (range u) ≤ Φ F ψ j := adjoin.mono _ _ _ (range_subset_iff.2 hu)
  have pos : 0 < (C + 1) * m + m := Nat.add_pos_right _ hm
  obtain ⟨index_three, -⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi _ L ι h_reindex_indep
  choose α β hα cα hβ using lifting_algebra_homomorphism_from_slices (F := F) hP hC cubic_polynomial_derivation_existence_localization ge bi pj h_reindex_indep
  have im := fun l => mapped_sub ((β l).comp (IntermediateField.inclusion le).toRingHom) (α l : B →+* L) (fun a => hβ l (IntermediateField.inclusion le a)) (θ := θ)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC cubic_polynomial_derivation_existence_localization ge bi hs h_reindex_indep l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp ((im l).1 h_remaining_7 (j i a))
  have eventually_nonempty_reduction : ∀ l {O}, Over F O → Over F (O.comap (α l : B →+* L)) := fun l O o a => show α l _ ∈ O from (α l).commutes a ▸ o a
  have a0 : IsIntegral (Φ F ψ ι) ((α (.inl ⟨0, pos⟩) : B →+* L) θ) := (al.isAlgebraic θ).isIntegral.map_of_comp_eq (β _) _ (RingHom.ext (hβ _))
  have residue_field_ring_hom_composition := adjoin_generator_implies_algebraic (top _) (minpoly.monic a0) (minpoly.aeval _ _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = single_element ψ (ι ∘ π) / single_element ψ ι :=
    ⟨fun π => ⟨single_element ψ (ι ∘ π) / single_element ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have eval_option_sum : adjoin F (range x) = ⊤ := adjoin_range_eq_top_discriminant_field_independence (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  obtain ⟨w, hw⟩ : ∃ w : Option σ₀ → Φ F ψ j, ∀ a, algebraMap _ B (w a) = a.elim (MvPolynomial.aeval u p)⁻¹ u := ⟨fun a => a.elim
    ⟨_, le (inv_mem (algebra_adjoin_le_adjoin F _ ((Algebra.adjoin_range_eq_range_aeval F u).ge ⟨p, rfl⟩)))⟩ fun i => ⟨_, le (subset_adjoin _ _ ⟨i, rfl⟩)⟩, fun a => by cases a <;> rfl⟩
  have embed_torsion : ∀ l a, algebraMap _ L (β l (w a)) = α l (a.elim (MvPolynomial.aeval u p)⁻¹ u) := fun l a => (hβ l _).trans (congrArg (α l) (hw a))
  have quaternion_complex_linear_matrix : g • single_element ψ ι ≠ 0 := smul_ne_zero degree_bound_s index_three
  have wronskian_valuation_bounds : (g • single_element ψ ι) ^ (C + 1) * (∏ l, α l (l.elim (fun _ => MvPolynomial.aeval u p) fun _ => φ)) * (g • single_element ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ quaternion_complex_linear_matrix) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 (by cases l; exacts [pair_zero_eq_encode_decode_state, phi_is_nonzero]))) quaternion_complex_linear_matrix
  refine ⟨hD F (Φ F ψ ι) L σ _ _ z D x _ (fun l a => β (.inl l) (w a)) _ teichmuller_rep_eval (adjoin_top_is_algebraic eval_option_sum) residue_field_ring_hom_composition pos wronskian_valuation_bounds (fun l => ⟨_, _, top _, fun O o h => (im (.inl l)).2 O χ ?_⟩) fun O o => ?_, residue_field_ring_hom_composition⟩
  · have h : ∀ a : Option σ₀, a.elim (MvPolynomial.aeval u p)⁻¹ u ∈ O.comap (α (.inl l) : B →+* L) := fun a => show α _ _ ∈ O from embed_torsion _ a ▸ h a
    have o := eventually_nonempty_reduction (.inl l) o
    generalize O.comap (α (.inl l) : B →+* L) = O at h o ⊢
    refine (make_tuple O o).2 (fun i => h (some i)) (le_antisymm ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => o _) fun i => h (some i))) ?_)
    have := (O.valuation_le_one_iff _).2 (h none)
    rwa [Option.elim, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 pair_zero_eq_encode_decode_state)] at this
  have h0 : ∀ π : Equiv.Perm _, cone_small_valuation D O m (g • single_element ψ ι * (single_element ψ (ι ∘ π) / single_element ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ index_three]
    exact hg π O o
  have h3 : cone_small_valuation D O m (g • single_element ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  have q := fun l => one_2 h1 h2 pair_zero_eq_encode_decode_state (binomial_poly_def h1 h2 dp) phi_is_nonzero (α l) (w := algebraMap _ L ∘ fun a => β l (w a)) (embed_torsion l) (b' := algebraMap Ω L ∘ b) (fun i => cα l (b i)) (make_tuple _ (eventually_nonempty_reduction l o.2)).1
  choose v v0 v1 v2 using fun l => (q (.inl l)).1
  choose v' kronecker_delta_index period_matrix_col0 period_matrix_col1 using fun l => (q (.inr l)).2
  simp only [← v2]
  exact derivation_valuation_product_estimate o.2 α _ (algebraMap _ L ∘ x) (v := Sum.elim v v') (Sum.forall.2 ⟨v0, kronecker_delta_index⟩) (Sum.forall.2 ⟨v1, period_matrix_col0⟩) h3
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prod_card_bound α hα π]; exact h0 _) period_matrix_col1
theorem fin (hF : implies_full_data) (hR : multivariate_polynomial_vanishing_condition) (hP : steinberg_definition) (hD : height_property_from_product_bound) (hN : height_property_from_algebraically_independent_set) (hC : matrix_rank_condition) {k Ω R τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} (tangent_struct : field_extension_finitely_generated k Ω) (tb : IsTranscendenceBasis k t) (cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated Ω R) (ty : IsTranscendenceBasis Ω y) (ge : algebraic_elements_in_bottom Ω R)
    {m c r l N₀ : ℕ} (hm : 0 < m) {b : Fin l → Ω} (monomial_eval_polynomial_representation_degree : range b ⊆ range t) {ψ : Fin r → R} (bi : psi_conditions Ω ψ)
    (hb : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), universal_embedding_property k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => good_function_structure_probabilistic_independence_bounds k t y ι m c b (g • single_element ψ ι)) (h4 : 4 ≤ N₀) (C : ℕ → ℕ)
    (hB : ∀ N ≥ N₀, ∀ (A : Set τ) [Fintype ↥Aᶜ] (F : IntermediateField k Ω), F = adjoin k (t '' A) → universal_embedding_property F Ω R (Fin N × Fin r) fun B _ _ _ _ j => let z := Z (fun i : ↥Aᶜ => t i) y j
      Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B ∧ ∀ D, tangent_space_structure (k := F) z D → ∀ u : ↥Aᶜ ⊕ (Fin N × Fin r) × κ → B, IsTranscendenceBasis F u →
        (∀ i, ∃ g g', full_diophantine_data D m (fun O => ht z O ^ c) g ∧ full_diophantine_data D m (fun O => ht z O ^ c) g' ∧ g / g' = u i) → valuation_witness_condition F u z (C N)) :
    ∃ i ≤ card τ, universal_embedding_property k Ω R (Fin ((iterate_99 C m c)^[i + 1] N₀ * r)) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, transcendence_basis_derivation_property k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  classical
  have := char_zero_extension k Ω
  obtain ⟨i, hi, A, max_valuation, extended_model⟩ := exists_maximal_set_with_growth_property (fun i A => ∀ (Λ : Type) [Fintype Λ], card Λ ≤ (iterate_99 C m c)^[i] N₀ → universal_embedding_property k Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ k ψ ι) (algebraMap Ω L ∘ t) A)
    fun _ Λ _ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  refine ⟨i, hi, ?_⟩
  have h5 := A_iterate_increasing C hm c N₀ i
  rw [Function.iterate_succ_apply'] at max_valuation ⊢
  generalize (iterate_99 C m c)^[i] N₀ = N at max_valuation extended_model h5
  obtain ⟨F, n, s, e, hs, top, transcendence_basis_extraction, h_teichmuller_rep⟩ := step_indicator_diff_orthogonal_pair_lattice_steps tb A
  have lift_upper_half_plane : F = adjoin k (t '' A) := by
    rw [← F.lift_top, ← top, lift_adjoin, ← range_comp, image_eq_range, ← e.surjective.range_comp]
    exact congrArg (adjoin k <| range ·) (funext hs)
  have := char_zero_extension k F
  have exponential_map_definition : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have finrank_eigenspace_bound_and_ker_condition : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := exponential_map_definition L i hi
    exact intermediate_field_element_is_algebraic (ha ▸ E.algebraMap_mem a)
  have monomial_basis_function : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], universal_embedding_property k Ω R (Λ × Fin r) fun L _ _ _ _ ι => ∃ g ≠ (0 : Ω), ∃ D, tangent_space_structure (k := F) (Z (fun i : ↥Aᶜ => t i) y ι) D ∧
      ∀ π : Equiv.Perm _, full_diophantine_data D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • single_element ψ (ι ∘ π)) := fun Λ _ _ L _ _ _ _ ι h_reindex_indep => by
    obtain ⟨g, degree_bound_s, hg⟩ := hb Λ
    obtain ⟨fL, -, -, h_convex_comb_3, -⟩ := hP.2 Ω R cubic_polynomial_derivation_existence_localization ge L _ ι h_reindex_indep
    have eval_mv_poly_times_discriminant_power : field_extension_finitely_generated k L := field_extension_finitely_generated.trans tangent_struct fL
    obtain ⟨D', h_d_exists_2, -⟩ := (hF F L (field_extension_finitely_generated.top F eval_mv_poly_times_discriminant_power) _ (Z (fun i : ↥Aᶜ => t i) y ι) (transcendence_basis_glue h_teichmuller_rep (h_convex_comb_3 κ y ty))).1
    refine ⟨g, degree_bound_s, D', h_d_exists_2, fun π O o => ?_⟩
    obtain ⟨-, -, -, valuation_bound_fn, -⟩ := hP.2 Ω R cubic_polynomial_derivation_existence_localization ge L _ (ι ∘ π) (reindexing_preserves_independence h_reindex_indep π)
    obtain ⟨D₁, f₁, -⟩ := (hF k L eval_mv_poly_times_discriminant_power _ (Z t y (ι ∘ π)) (transcendence_basis_glue tb (valuation_bound_fn κ y ty))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact exponential_map_definition L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR k F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_d_exists_2) e2).2 O o _ _ _).1 (hg L _ (reindexing_preserves_independence h_reindex_indep π) D₁ f₁ O o.val_tendsto_inf)
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R cubic_polynomial_derivation_existence_localization (Fin N × Fin r)
  obtain ⟨ring_int_embedding, le, -⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi (Fin N) B j pj
  have ev : ∀ i, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact finrank_eigenspace_bound_and_ker_condition B _ i hi
    refine by_contra fun q => extended_model i hi fun Λ _ hs L _ _ _ _ ι h_reindex_indep => by_contra fun nd => q ?_
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin N × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin N]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, graph_subalgebra⟩ := hP.2 Ω R cubic_polynomial_derivation_existence_localization ge L _ ι h_reindex_indep
    obtain ⟨α, hα⟩ := graph_subalgebra B _ j ε pj
    have n1 : IsAlgebraic (adjoin (Φ k ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨max_valuation Λ (hs.trans (iterated_bound_function_increasing C hm c N)) L ι h_reindex_indep, h⟩))
    have a1 : ∀ a : Φ k ψ ι, IsAlgebraic (Φ F ψ j) ((α : L →+* B) (algebraMap _ L a)) := fun a =>
      intermediate_field_element_is_algebraic (le Λ ε (discriminant_field_monotone_under_map ψ (α.restrictScalars F) (j' := j ∘ ε) hα a (discriminant_field_extension_monotone ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ j) ((α : L →+* B) a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i'))).mpr (finrank_eigenspace_bound_and_ker_condition B _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i))).mp (algebraic_preserved_under_ring_hom_discriminant_field_independence (α : L →+* B) a1 a2 n1)
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, hB⟩ := hB N h5 A F lift_upper_half_plane B j pj
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : k, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap k Ω d)) := fun d => intermediate_field_element_is_algebraic ((Φ F ψ j).algebraMap_mem (algebraMap k F d))
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => algebraic_preserved_under_ring_hom_discriminant_field_independence (algebraMap Ω B) a1 (forall_mem_range.2 ev) (tb.isAlgebraic_field.isAlgebraic a)
    exact ⟨fun x => algebraic_preserved_under_ring_hom_discriminant_field_independence (RingHom.id B) a3 (fun x hx => intermediate_field_element_is_algebraic hx) (a_le_t_minus_invR_times_J_with_Q.isAlgebraic x)⟩
  obtain ⟨g, degree_bound_s, D, linear_combination_derivatives_root_height_bounds_3, hg⟩ := by
    letI := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
    exact @monomial_basis_function (Fin N) _ _ B _ _ _ (.of_algebraMap_eq fun _ => rfl) j pj
  have hz : ∀ O, Over F O → ht (algebraMap Ω B ∘ b) O ≤ ht (Z (fun i : ↥Aᶜ => t i) y j) O := fun O o => ht_monotone_in_diameter (height_one_le_derivation_approximation_framework _ _) fun a => by
    obtain ⟨i, e⟩ := monomial_eval_polynomial_representation_degree ⟨a, rfl⟩
    rw [Function.comp_apply, ← e]
    by_cases hi : i ∈ A
    · obtain ⟨d, e⟩ := exponential_map_definition B i hi
      exact ((O.valuation_le_one_iff _).2 (e ▸ o d)).trans (height_one_le_derivation_approximation_framework _ _)
    · exact valuation_le_height (Z (fun i : ↥Aᶜ => t i) y j) O (.inl ⟨i, hi⟩)
  have := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨S, hS, tsum_power_series⟩ := exists_isTranscendenceBasis_subset (R := F) (range fun π : Equiv.Perm (Fin N × Fin r) => single_element ψ (j ∘ π) / single_element ψ j)
  obtain ⟨η⟩ := Cardinal.eq.1 (linear_combination_derivatives_root_height_bounds_3.tb.cardinalMk_eq tsum_power_series)
  have hu := fun i => hS (η i).2
  have hg' := fun π O (o : derivation_on_ideal_derivation_extension_algebraic F O) => (hg π O o).mono (pow_le_pow_left' (hz O o.2) c)
  obtain ⟨p, θ, φ, χ, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := hB D linear_combination_derivatives_root_height_bounds_3 _ (tsum_power_series.comp_equiv η) fun i => let ⟨π, e⟩ := hu i; ⟨_, _, hg' π, hg' 1, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 degree_bound_s)]; exact e⟩
  have extended_model := rank_bound_induction hP hD hC cubic_polynomial_derivation_existence_localization ge bi c hm b (h4.trans h5) j pj al hu ⟨p, θ, φ, χ, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, fun O o => ⟨(mul_le_mul' le_rfl (hz O o)).trans (bound_le_two_pow_threshold O o).1, (bound_le_two_pow_threshold O o).2⟩⟩
  intro L _ _ _ _ ι₀ p₀
  have cd : card ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) = iterate_99 C m c N := by simp [iterate_99]
  obtain ⟨ι, h_reindex_indep⟩ : ∃ ι : ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) × Fin r → R →ₐ[Ω] L, derivation_extension_data ι :=
    ⟨_, reindexing_preserves_independence p₀ (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, cd, Fintype.card_fin]))⟩
  obtain ⟨g, degree_bound_s, D', h_d_exists_2, hg⟩ := monomial_basis_function _ L ι h_reindex_indep
  have extended_model := extended_model L ι h_reindex_indep
  obtain ⟨g1, g2⟩ := @extended_model _ (_) (_) _ D' g degree_bound_s h_d_exists_2 hg
  have independent_2 : AlgebraicIndependent (Φ k ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (max_valuation _ cd.le L ι h_reindex_indep) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := trdeg_eq_via_adjoin_embedding (W := Φ k ψ ι) (E := Φ F ψ ι) rfl rfl transcendence_basis_extraction independent_2
  refine ⟨Φ k ψ ι, hN k F (Φ F ψ ι) (Φ k ψ ι) φ n s transcendence_basis_extraction.1 top (adjoin_finite_is_finitely_generated (E := Φ k ψ ι) rfl) ⟨eval_alg_hom, alg_hom_def⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => intermediate_field_element_is_algebraic (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => single_element ψ (ι ∘ π) / single_element ψ ι, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => intermediate_field_element_is_algebraic (subset_adjoin Ω _ (subset_adjoin k _ h))
  exact algebraic_preserved_under_ring_hom_discriminant_field_independence (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end transcendence_main_conjectures.iterated_bound_algebraicity.V
