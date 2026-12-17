import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : monomial_order_type σ} {G : Finset W} {e : Basis σ K W} {M : σ → lattice_integral_closure K} {E E' : lattice_integral_closure K} {i : σ}

variable (L Ω o G e M E i) in
def solution_point_data : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, monomial_order_lt_single o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ mem_3 V (weight_function_sieve_bilinear_intersection_axioms E V) (G : Set W)) ∧ finset_nontrivial (H.image (e.repr · i)) ∧ equivalent_characters L Ω (norm_of_finset K (H.image (e.repr · i))) (M i + E)

theorem solution_point_data.mul (h : solution_point_data L Ω o G e M E i) {R : Finset K} (nR : finset_nontrivial R) (s : equivalent_characters L Ω E' (E + norm_of_finset K R)) :
    solution_point_data L Ω o G e M E' i := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have e1 : (R • H).image (e.repr · i) = R * H.image (e.repr · i) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_smul, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨r, hr, h, hh, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨h, hh, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, hr, h, hh, rfl⟩, by simp⟩
  refine ⟨R • H, fun w hw => ?_, e1 ▸ nR.mul h2, fun V hV => ?_⟩
  · obtain ⟨r, hr, h, hh, rfl⟩ := Finset.mem_smul.mp hw
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => submodule_smul_mem_iff r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, S_bound_add_le_shift, mul_comm]
    exact mul_le_mul' le_rfl (valuation_of_element_le_integral_closure nR V hr)
  · rw [e1, valuation_of_integral_closure_mul nR h2, h3 V hV, S_bound_add_le_shift, S_bound_add_le_shift, s V hV, S_bound_add_le_shift, mul_comm, mul_assoc]

theorem exists_witness_family_from_span (hc : chain_of_boxes L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ mem_3 V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬monomial_order_lt_single o i j}) ∧ w ∈ mem_3 V (γ * weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V) (G : Set W)) :
    solution_point_data L Ω o G e M (norm_of_finset K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, monomial_order_lt_single o i j → e.repr g j = 0) ∧ ∀ V, g ∈ mem_3 V (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (unit_valuation_membership hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (unit_valuation_membership hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → weight_function_sieve_bilinear_intersection_axioms (M i + norm_of_finset K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := divisor_valuation_exists_nonzero (M i) V
    obtain ⟨u, -, hu⟩ := divisor_valuation_exists_nonzero (norm_of_finset K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact monomial_order_lt_single.order_relation_irreflexive o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, monomial_order_lt_single.order_relation_irreflexive o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        monomial_order_lt_single.order_relation_irreflexive o i (monomial_order_lt_single.trans h' hj)) hz)), submodule_smul_mem_iff u (by simp [hu]) hm⟩
    have := valuation_coefficient_bound_valuation_module_main_theorems (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (mem_sub_map (e.coord i) this)
    rw [S_bound_add_le_shift, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : finset_nontrivial (G'.image (e.repr · i)) := by
    by_contra hn
    refine (divisor_valuation_pos _ _).not_ge (ge ⊤ over_top_valuation_subring 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => valuation_of_element_le_integral_closure n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, e_image_finset⟩ := valuation_of_integral_closure_attained (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := divisor_valuation_exists_nonzero (norm_of_finset K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← e_image_finset, S_bound_add_le_shift, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ divisor_valuation_pos _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (monomial_order_lt_single.sum_phi o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact submodule_smul_mem_iff _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (divisor_valuation_ne_zero _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem exists_indexed_finitely_generated (h : ∀ i, solution_point_data L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), height_condition_complex L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem exists_list_with_finite_decomposition {J : Type} (q : J → List K) (h : ∀ j, list_not_in_image Ω (q j)) (s : Finset J) : ∃ l : List K, list_not_in_image Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, finset_nontrivial Q ∧ equivalent_characters L Ω (list_norm_sum K l) (list_norm_sum K (q j) + norm_of_finset K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [list_not_in_image], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := list_has_integral_closure_finset (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [valuation_list_append, S_bound_add_le_shift, S_bound_add_le_shift, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := list_has_integral_closure_finset (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [valuation_list_append, S_bound_add_le_shift, S_bound_add_le_shift, s V hV, s' V hV, S_bound_add_le_shift, valuation_of_integral_closure_mul n n', mul_left_comm]⟩

end

theorem lift_spec_morphism : lift_from_setup_hypotheses := by
  intro height_with_unity_prepended gaussian_summability_bound h_intro_var hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := height_with_unity_prepended L Ω K t x ht hx B hB
  have one : ∀ (o : monomial_order_type σ) M, chain_of_boxes L Ω o G e M → ∀ i, ∃ q : List K, list_not_in_image Ω q ∧ ∀ (l : List K) (Q : Finset K), finset_nontrivial Q →
      equivalent_characters L Ω (list_norm_sum K l) (list_norm_sum K q + norm_of_finset K Q) → solution_point_data L Ω o G e M (X + list_norm_sum K (x :: l)) i ∧
        0 < B (ef K t) (M i + (X + list_norm_sum K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬monomial_order_lt_single o i j}))
    obtain ⟨P, T, quartic_poly_t, z_j_not_in_T, s⟩ := h_intro_var L Ω K t x ht hx (X - norm_of_finset K S)
    obtain ⟨q, R, h1, nR, s'⟩ := gaussian_summability_bound L Ω K t x ht hx K x rfl T z_j_not_in_T
    refine ⟨q, h1, fun l Q h_size_bound_10 s'' => ?_⟩
    have a : solution_point_data L Ω o G e M (X + list_norm_sum K l) i := (exists_witness_family_from_span hc i h).mul ((quartic_poly_t.mul nR).mul h_size_bound_10) fun V hV => by
      have := s V hV
      rw [valuation_sub_div, valuation_sub_div, div_eq_div_iff (divisor_valuation_ne_zero _ V) (divisor_valuation_ne_zero _ V)] at this
      rw [S_bound_add_le_shift, s'' V hV, S_bound_add_le_shift, s' V hV, S_bound_add_le_shift, S_bound_add_le_shift, valuation_of_integral_closure_mul (quartic_poly_t.mul nR) h_size_bound_10, valuation_of_integral_closure_mul quartic_poly_t nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + list_norm_sum K (x :: l) = X + list_norm_sum K l + norm_of_finset K ({1, x} : Finset K) := by rw [valuation_list_cons]; abel
    refine ⟨a.mul (finset_pair_satisfies_predicate x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.valuation_eventually_max.symm.equivalence_implies_property_transfer (integral_closure_is_integral_valuation_module_main_theorems n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q q_bracket_bound pm_identity using one o M hc
  choose q' h_q_exists_3 h_q_prime_prop using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := exists_list_with_finite_decomposition (L := L) (Sum.elim q q') (by rintro (j | j); exacts [q_bracket_bound j, h_q_exists_3 j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => pm_identity i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => h_q_prime_prop i l Q h.1 h.2
  obtain ⟨H, hH⟩ := exists_indexed_finitely_generated fun i => (a i).1
  obtain ⟨H', h_apply_27⟩ := exists_indexed_finitely_generated fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => algebraic_over_omega (F := K) hx rfl u (by simp [h])) (h1 u), hH, h_apply_27, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem implication_chain_holds_valuation_module_main_theorems : prop_implication_chain_h_valuation_module_main_theorems := by
  intro ⟨hC, _⟩ h_analytic_solution h_inj_result L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', convolution_shift_identity_witt_vector_measure, hH, h_apply_27, hd⟩ := h_inj_result L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := h_analytic_solution L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : alg_closed_char_zero_with_transcendental_ext Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, weight_function_sieve_bilinear_intersection_axioms (X + list_norm_sum K (l.map d)) V = weight_function_sieve_bilinear_intersection_axioms (X + list_norm_sum K l) V := fun V => by
    rw [S_bound_add_le_shift, S_bound_add_le_shift]
    congr 1
    clear hS hd hH h_apply_27 convolution_shift_identity_witt_vector_measure
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, valuation_list_cons, valuation_list_cons, S_bound_add_le_shift, S_bound_add_le_shift, valuation_of_integral_closure_pair, valuation_of_integral_closure_pair, hd' u (hl u (by simp)),
        ih fun v frame_derivative_formula => hl v (by simp [frame_derivative_formula])]
      rfl
  have key : ∀ (o : monomial_order_type σ) M (H : σ → Finset (σ →₀ K)), height_condition_complex L Ω o G e M (X + list_norm_sum K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (ef K t) (M i + (X + list_norm_sum K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), height_condition_complex L Ω o G e M (X + list_norm_sum K (l.map d)) H₁ ∧
        ∀ i, 0 < (monomial_weight Ω ((H₁ i).image (· i))).degree_2 := fun o M H hH hm hd => by
    have n : ∀ i, finset_nontrivial (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, equivalent_characters L Ω (norm_of_finset K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + list_norm_sum K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, valuation_of_integral_closure_eq_sup (n i), valuation_of_integral_closure_eq_sup (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, S_bound_add_le_shift, S_bound_add_le_shift (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.def_X F (d x) (hd' x hxF) _ _ (n i).map_ne_x).fibre
      have p := mul_pos (one_pos.trans_le (finrank_ge_one hC hx (hd' x hxF))) (hd i)
      rw [← (s i).valuation_eventually_max.right hB, norm_of_finset, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, exponential_size_bound, product_le_exponential⟩ := key o' M' H' h_apply_27 (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, exponential_size_bound, fun i => ⟨a2 i, product_le_exponential i⟩⟩
  obtain ⟨v, frame_derivative_formula, rfl⟩ := List.mem_map.mp hu
  exact convolution_shift_identity_witt_vector_measure v frame_derivative_formula c (by rw [← hd' v (hl v frame_derivative_formula), e0, ← IsScalarTower.algebraMap_apply])

end bounded_height_framework.scheme_height_bounds.integral_element_structure
