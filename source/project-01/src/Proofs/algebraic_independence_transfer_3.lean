import Proofs.bounded_degree_transcendence
import Proofs.subfield_lifting_tower
import Proofs.separability_adjoin_lifts
import Proofs.adjoin_equivalence_dichotomy

set_option autoImplicit false
namespace transcendence_main_conjectures.adjoin_approximation_transfer
open MvPolynomial hiding funext
open IntermediateField Set transcendence_main_conjectures.main_existence_and_tower_bounds
open Filter hiding map
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem mv_poly_vanishing_transfer_between_points (h : ∀ t, polynomial_data_structure n y t → polynomial_data_structure n y' t) {P : MvPolynomial σ ℂ} (c : main_construction_polynomial_degree_height_tower n y P) : main_construction_polynomial_degree_height_tower n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem evaluation_condition_transfer_between_points (h : ∀ t, polynomial_data_structure n y t → polynomial_data_structure n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : polynomially_bounded_transcendence_valuation_bounds n y η m f) : polynomially_bounded_transcendence_valuation_bounds n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, mv_poly_vanishing_transfer_between_points h h4, mv_poly_vanishing_transfer_between_points h h5, mv_poly_vanishing_transfer_between_points h reduction_coordinate_height_dichotomy, h7⟩
theorem sigma_fst_is_type_fn (grw : transcendence_main_conjectures.valuation_extension_and_approximation) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : polynomial_data_structure n (Sum.elim y₀ z) t → polynomial_data_structure n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem int_pair_to_rat_pair (wd : derivation_frame_existence.primcodable_structure.bounded_coefficient_characterization) (grw : transcendence_main_conjectures.valuation_extension_and_approximation) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → scaled_val_at_bound n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (transcendence_main_conjectures.aeval_adjoin_separability.isomorphic_extension_criterion h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ transcendence_main_conjectures.aeval_adjoin_separability.cast_to_complex T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (transcendence_main_conjectures.aeval_adjoin_separability.cast_to_complex T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem one_2 (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) (index_to_variable : transcendence_main_conjectures.not_implies_x) (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures) (valuation_extremality_implies_polynomial_growth_approximation : transcendence_main_conjectures.implies_approximation_transcendence_main_conjectures) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (bound_A_by_F : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : graded_data_structure m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, main_construction_polynomial_degree_height_tower n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, polynomially_bounded_transcendence_valuation_bounds n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.transcendence_basis_derivation_property F (adjoin F (range x)) := by
  obtain ⟨poly_f, m0, pair_zero_eq_eq, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, h_main_existence, hχ⟩ := base_iteration_existence_corollary φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((coeffs_union_of_finset F L φ _ y).2 _).2 e bound_A_by_F A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (eval_map_iff_aeval χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.transcendence_basis_derivation_property F W := gt_transcendence_basis_from_algebraic_independence main_result_6_2 sigma_tendsto_at_top h_main_existence (fun o => adjoin_algebraic_of_algebraically_independent χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 pair_zero_eq_eq) ind m0 fun fg D G_composition o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((valuation_extremality_implies_polynomial_growth_approximation F W χ _ y s r η m (f o) _ h_main_existence bound_A_by_F (index_to_variable F W fg _ _ D G_composition inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, h_main_existence, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem main_result_assembly_from_hypotheses (wd : derivation_frame_existence.primcodable_structure.bounded_coefficient_characterization) (tr : derivation_frame_existence.primcodable_structure.transcendence_height_bounds) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) (intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz : derivation_approximation_framework.bounded_intermediate_subfields) (map_preserves_property_substitution_chain_rule : derivation_approximation_framework.rational_point_structure) (grw : transcendence_main_conjectures.valuation_extension_and_approximation) (index_to_variable : transcendence_main_conjectures.not_implies_x) (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures)
    (valuation_extremality_implies_polynomial_growth_approximation : transcendence_main_conjectures.implies_approximation_transcendence_main_conjectures) : transcendence_main_conjectures.existence_of_bad_index := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, bound_A_by_F, h_trans_basis⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, bound_A_by_F⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, bound_A_by_F⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← h_trans_basis]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => one_2 φ main_result_6_2 sigma_tendsto_at_top index_to_variable coeffs_union_of_finset valuation_extremality_implies_polynomial_growth_approximation κ e bound_A_by_F (mod_index C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, mv_poly_vanishing_transfer_between_points (sigma_fst_is_type_fn grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, evaluation_condition_transfer_between_points (sigma_fst_is_type_fn grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz F L fg) gt fun W => map_preserves_property_substitution_chain_rule F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (int_pair_to_rat_pair φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (int_pair_to_rat_pair φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, polynomial_data_structure n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (bound_A_by_F.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (sigma_fst_is_type_fn grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, main_construction_polynomial_degree_height_tower n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => eval_map_iff_aeval φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((coeffs_union_of_finset F L φ _ κ).2 _).2 e bound_A_by_F P).mono fun n c => .inr ⟨_, mv_poly_vanishing_transfer_between_points (sigma_fst_is_type_fn grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, det_valuation⟩, h_lattice_le_t, hn⟩, q, a0, sum_selected_in_T⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := transcendence_main_conjectures.aeval_adjoin_separability.pad_prefix T h_lattice_le_t
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, det_valuation, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show polynomial_data_structure n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (sum_selected_in_T _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end transcendence_main_conjectures.adjoin_approximation_transfer
