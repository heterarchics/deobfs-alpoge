import Proofs.bounded_coeff_dependence
set_option autoImplicit false

namespace derivation_frame_existence.primcodable_structure
open MvPolynomial
namespace ring_hom_commutes
variable {ι κ K L : Type} [Field K] [Field L] (φ : K →+* L) {b c p : ℕ} {y : ι → K}

theorem ev (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem wronskian_2x2 (u : Fin p → K) (v : Fin p → Fin p → K) : to_matrix (φ ∘ u) (fun a i => φ (v a i)) = φ (to_matrix u v) := by
  rw [to_matrix, to_matrix, RingHom.map_det]
  congr 1
  ext a i
  exact (map_div₀ φ _ _).symm

theorem sc_iterate_predicate (s ξ : K) (τ u : Fin p → K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) : sigma_tendsto_at_top (φ s) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (sigma_tendsto_at_top s τ u ξ k) := by
  rcases k with (_ | k) | _ | k | k <;> simp [sigma_tendsto_at_top]

theorem option_elim_commutes_with_ring_hom (u : K) (τ : ι → K) : (fun o : Option ι => o.elim (φ u) (φ ∘ τ)) = φ ∘ fun o : Option ι => o.elim u τ :=
  _root_.funext fun o => by cases o <;> rfl

variable [Fintype ι]

theorem val_surjective_onto_L {t : L} (h : Val b (φ ∘ y) t) : ∃ s, φ s = t := h.elim fun P q => ⟨_, (ev φ y P).symm.trans q.2⟩

theorem val {t : K} : Val b (φ ∘ y) (φ t) ↔ Val b y t := exists_congr fun P => and_congr_right' (by rw [ev, φ.injective.eq_iff])

theorem surjective_onto_L {t : L} (h : scaled_val_at_bound b (φ ∘ y) t) : ∃ s, φ s = t := by
  obtain ⟨s, n, u, v⟩ := h
  obtain ⟨s, rfl⟩ := val_surjective_onto_L φ u
  obtain ⟨r, e⟩ := val_surjective_onto_L φ v
  exact ⟨r / s, by rw [map_div₀, e, mul_div_cancel_left₀ _ n]⟩

theorem isomorphic_extension_criterion {t : K} : scaled_val_at_bound b (φ ∘ y) (φ t) ↔ scaled_val_at_bound b y t := by
  refine ⟨fun ⟨s, n, u, v⟩ => ?_, fun ⟨s, n, u, v⟩ => ⟨φ s, (map_ne_zero φ).2 n, (val φ).2 u, by rw [← map_mul]; exact (val φ).2 v⟩⟩
  obtain ⟨r, rfl⟩ := val_surjective_onto_L φ u
  exact ⟨r, (map_ne_zero φ).1 n, (val φ).1 u, (val φ).1 (by rw [map_mul]; exact v)⟩

theorem adjoin_algebraic_of_algebraically_independent (t : K) : polynomial_data_structure b (φ ∘ y) (φ t) ↔ polynomial_data_structure b y t := by
  have s : ∀ a : Fin b → K, ∑ k, φ (a k) * φ t ^ (k : ℕ) = 0 ↔ ∑ k, a k * t ^ (k : ℕ) = 0 := fun a => by
    simp only [← map_pow, ← map_mul, ← map_sum, map_eq_zero]
  refine ⟨fun ⟨a, n, u, v⟩ => ?_, fun ⟨a, n, u, v⟩ => ⟨fun k => φ (a k), fun z => n (_root_.funext fun k => (map_eq_zero φ).1 (congrFun z k)),
    fun k => (val φ).2 (u k), (s a).2 v⟩⟩
  choose r hr using fun k => val_surjective_onto_L φ (u k)
  obtain rfl : (fun k => φ (r k)) = a := _root_.funext hr
  exact ⟨r, fun z => n (_root_.funext fun k => (congrArg φ (congrFun z k)).trans (map_zero φ)), fun k => (val φ).1 (u k), (s r).1 v⟩

theorem fderiv_re_eq_mul_re : independent_pair_structure b (φ ∘ y) ↔ independent_pair_structure b y := forall_congr' fun P => by rw [ev, map_eq_zero]

theorem implies_surjectivity {u : K} {v : ι → L} (h : local_solution_data_group_action_analytic_solution b (φ ∘ y) (φ u) v) (a : ι) : ∃ s, φ s = v a := by
  obtain ⟨R, -, -, n, e⟩ := h
  have e := e a
  rw [option_elim_commutes_with_ring_hom, ev] at n
  rw [option_elim_commutes_with_ring_hom, ev, ev] at e
  exact ⟨_, (map_div₀ φ _ _).trans ((div_eq_iff n).2 ((map_neg φ _).trans (neg_eq_of_add_eq_zero_right e)))⟩

theorem exists_root_extending_independent_tuple {u : K} {v : ι → K} : local_solution_data_group_action_analytic_solution b (φ ∘ y) (φ u) (fun a => φ (v a)) ↔ local_solution_data_group_action_analytic_solution b y u v := exists_congr fun R => by
  rw [option_elim_commutes_with_ring_hom]
  simp only [ev, ← map_mul, ← map_add, map_eq_zero, map_ne_zero]

theorem val_compatibility {y' : ι → L} {h h' : Fin c → κ → K} {H H' : Fin c → κ → L} (e0 : ∀ i, y' i = φ (y i)) (e1 : ∀ j k, H j k = φ (h j k)) (e2 : ∀ j k, H' j k = φ (h' j k)) :
    auxiliary_structure_for_height_bound b y' H H' ↔ auxiliary_structure_for_height_bound b y h h' := by
  refine forall_congr' fun k => exists_congr fun N => and_congr_right' (and_congr_right' ?_)
  have e : Sum.elim y' (Sum.elim (fun j => H j (k j)) fun j => H' j (k j)) = φ ∘ Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j)) :=
    _root_.funext fun s => by rcases s with s | s | s; exacts [e0 s, e1 s _, e2 s _]
  have s : ∀ Q : Fin c → K, (N : L) = ∑ j, H j (k j) * φ (Q j) ↔ (N : K) = ∑ j, h j (k j) * Q j := fun Q => by
    rw [← φ.injective.eq_iff, map_natCast, map_sum]
    simp only [e1, map_mul]
  rw [e]
  refine ⟨fun ⟨Q, u, v⟩ => ?_, fun ⟨Q, u, v⟩ => ⟨fun j => φ (Q j), fun j => (val φ).2 (u j), (s Q).2 v⟩⟩
  choose r hr using fun j => val_surjective_onto_L φ (u j)
  obtain rfl : (fun j => φ (r j)) = Q := _root_.funext hr
  exact ⟨r, fun j => (val φ).1 (u j), (s r).1 v⟩

end ring_hom_commutes
open ring_hom_commutes

theorem transcendence_transfer_holds : transcendence_height_bounds := by
  intro ι K L _ _ _ φ E b p y
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have ring_int_embedding : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), to_matrix (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ to_matrix u v ≠ 0 := fun u v => by rw [wronskian_2x2, z]
  have e1 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f : K) (i : Option (Fin p)),
      to_matrix (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f / i.elim 1 (φ ∘ τ) = φ (to_matrix u v ^ m / f / i.elim 1 τ) := fun u τ v m f i => by
    rw [wronskian_2x2]
    cases i <;> simp
  have e2 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f ξ : K) k,
      sigma_tendsto_at_top ((to_matrix (φ ∘ u) (fun a i => φ (v a i)) * φ ξ) ^ m / φ f) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (sigma_tendsto_at_top ((to_matrix u v * ξ) ^ m / f) τ u ξ k) := fun u τ v m f ξ k => by
    rw [wronskian_2x2, ← map_mul, ← map_pow, ← map_div₀, sc_iterate_predicate]
  have phi_preserves_sum_condition : ∀ (ξ : K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)),
      Sum.elim (fun _ => 0) (fun _ => (φ ξ)⁻¹) k = φ (Sum.elim (fun _ => 0) (fun _ => ξ⁻¹) k) := fun ξ k => by cases k <;> simp
  refine ⟨adjoin_algebraic_of_algebraically_independent φ, fun τ' => ⟨fun ⟨c, lc, m, lm, u', v', index_map_x, f', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ => ?_, ?_⟩⟩
  · choose τ hτ using fun a => surjective_onto_L φ (h4 a).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    obtain ⟨f, rfl⟩ := surjective_onto_L φ h3
    choose ξ hξ using fun j => surjective_onto_L φ (h5 j).2.2.1
    obtain rfl : (fun j => φ (ξ j)) = index_map_x := _root_.funext hξ
    choose u hu using fun j i => surjective_onto_L φ ((h5 j).2.2.2 i).1
    obtain rfl : (fun j => φ ∘ u j) = u' := _root_.funext fun j => _root_.funext (hu j)
    choose v ratio_le_sum_cross using fun j a i => implies_surjectivity φ (u := u j i) ((h5 j).2.2.2 i).2 a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := _root_.funext fun j => _root_.funext fun a => _root_.funext (ratio_le_sum_cross j a)
    exact ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, (fderiv_re_eq_mul_re φ).1 h1, z.1 h2, (isomorphic_extension_criterion φ).1 h3, fun a => ⟨z.1 (h4 a).1, (isomorphic_extension_criterion φ).1 (h4 a).2⟩,
      fun j => ⟨z.1 (h5 j).1, (ring_int_embedding _ _).1 (h5 j).2.1, (isomorphic_extension_criterion φ).1 (h5 j).2.2.1, fun i => ⟨(isomorphic_extension_criterion φ).1 ((h5 j).2.2.2 i).1, (exists_root_extending_independent_tuple φ).1 ((h5 j).2.2.2 i).2⟩⟩,
      (val_compatibility φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).1 reduction_coordinate_height_dichotomy,
      (val_compatibility φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => phi_preserves_sum_condition (ξ j)).1 h7⟩
  · rintro ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩
    exact ⟨c, lc, m, lm, fun j => φ ∘ u j, fun j a i => φ (v j a i), fun j => φ (ξ j), φ f, (fderiv_re_eq_mul_re φ).2 h1, z.2 h2, (isomorphic_extension_criterion φ).2 h3,
      fun a => ⟨z.2 (h4 a).1, (isomorphic_extension_criterion φ).2 (h4 a).2⟩,
      fun j => ⟨z.2 (h5 j).1, (ring_int_embedding _ _).2 (h5 j).2.1, (isomorphic_extension_criterion φ).2 (h5 j).2.2.1, fun i => ⟨(isomorphic_extension_criterion φ).2 ((h5 j).2.2.2 i).1, (exists_root_extending_independent_tuple φ).2 ((h5 j).2.2.2 i).2⟩⟩,
      (val_compatibility φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).2 reduction_coordinate_height_dichotomy,
      (val_compatibility φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => phi_preserves_sum_condition (ξ j)).2 h7⟩

end derivation_frame_existence.primcodable_structure
