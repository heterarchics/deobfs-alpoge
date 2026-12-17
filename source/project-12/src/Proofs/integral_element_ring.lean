import Proofs.approximation_valuation_norm
import Proofs.valuation_weight_residue

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [approximation_class_valuation_derivation_core K t]
local notation "ι" => algebraMap K F

def twentieth_root_of_J : unit_ball_subring_valuation_derivation_core K t := ⟨t, valuation_t_le_one⟩
variable {K t} in
def element_in_image_of_embedding (g : unit_ball_subring_valuation_derivation_core K t) : Prop := ∃ c : K, (g : F) = ι c

structure data_struct where
  V : Type
  root : V
  κ : V → Type
  subfield_gen : ∀ x, Field (κ x)
  G : ∀ x, valuation_structure_valuation_derivation_core (κ x)
  ρ : ∀ x, unit_ball_subring_valuation_derivation_core K t →+* κ x
  ker : ∀ g : unit_ball_subring_valuation_derivation_core K t, valuation_lt_r K t g < 1 ↔ ∀ x, ρ x g = 0
  scale_selection_lt_one : ∀ g : unit_ball_subring_valuation_derivation_core K t, element_in_image_of_embedding g → ∀ x, ρ x g = 0 → valuation_lt_r K t g < 1
  coefficients_in_ring_of_integers : ∀ x z, z ∈ (G x).C ↔ ∃ g, element_in_image_of_embedding g ∧ z = ρ x g
  theta_diff_in_valuation_subring : ∀ x, ρ x (twentieth_root_of_J K t) ∉ (G x).C
  Adj : unit_ball_subring_valuation_derivation_core K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (twentieth_root_of_J K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] data_struct.subfield_gen

variable {K t}
theorem element_in_image_of_embedding.add {f g : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding f) (b : element_in_image_of_embedding g) : element_in_image_of_embedding (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem element_in_image_of_embedding.sub_2 {f g : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding f) (b : element_in_image_of_embedding g) : element_in_image_of_embedding (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem element_in_image_of_embedding.mul {f g : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding f) (b : element_in_image_of_embedding g) : element_in_image_of_embedding (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem element_in_image_of_embedding.pow {f : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding f) (n : ℕ) : element_in_image_of_embedding (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem element_in_image_of_embedding.one_2 : element_in_image_of_embedding (1 : unit_ball_subring_valuation_derivation_core K t) := ⟨1, by simp⟩

namespace data_struct
variable (R : data_struct K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (twentieth_root_of_J K t)
def valuation_structure_valuation_core_properties (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, element_in_image_of_embedding g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem case_analysis_map {g : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.coefficients_in_ring_of_integers x _).2 ⟨g, a, rfl⟩
theorem lift_to_QD {g : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.scale_selection_lt_one g a x h) x'
theorem valuation_structure_valuation_core_properties.count_ones {g : unit_ball_subring_valuation_derivation_core K t} (a : element_in_image_of_embedding g) : R.valuation_structure_valuation_core_properties 0 fun x => R.ρ x g :=
  ⟨fun x => valuation_structure_valuation_derivation_core.H.case_analysis_map (case_analysis_map a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem valuation_structure_valuation_core_properties.congr (a : R.valuation_structure_valuation_core_properties k y) (h : ∀ x, z x = y x) : R.valuation_structure_valuation_core_properties k z := by rwa [funext h]
theorem valuation_structure_valuation_core_properties.add (a : R.valuation_structure_valuation_core_properties k y) (b : R.valuation_structure_valuation_core_properties k z) : R.valuation_structure_valuation_core_properties k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem valuation_structure_valuation_core_properties.mul (a : R.valuation_structure_valuation_core_properties j y) (b : R.valuation_structure_valuation_core_properties k z) : R.valuation_structure_valuation_core_properties (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (case_analysis_map hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (case_analysis_map hg' f.1))
  have matrix_divisibility_implies_subspace_preservation := mul_lt_one_of_lt_of_le (a f hf) c2
  have four_element_fin_vector := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at matrix_divisibility_implies_subspace_preservation four_element_fin_vector
  convert Valuation.map_add_lt _ matrix_divisibility_implies_subspace_preservation four_element_fin_vector using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem valuation_structure_valuation_core_properties.pow (a : R.valuation_structure_valuation_core_properties j y) (n : ℕ) : R.valuation_structure_valuation_core_properties (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (valuation_structure_valuation_core_properties.count_ones element_in_image_of_embedding.one_2).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem valuation_structure_valuation_core_properties.up (o : R.valuation_structure_valuation_core_properties 1 fun _ => 1) (a : R.valuation_structure_valuation_core_properties j y) (h : j ≤ k) : R.valuation_structure_valuation_core_properties k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem valuation_structure_valuation_core_properties.add' (o : R.valuation_structure_valuation_core_properties 1 fun _ => 1) (a : R.valuation_structure_valuation_core_properties j y) (b : R.valuation_structure_valuation_core_properties k z) :
    R.valuation_structure_valuation_core_properties (max j k) fun x => y x + z x := (valuation_structure_valuation_core_properties.up o a (le_max_left _ _)).add (valuation_structure_valuation_core_properties.up o b (le_max_right _ _))
theorem linear_bound_13b_plus_1 {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (valuation_structure_valuation_derivation_core.stdBasis_x hc h0 d)
theorem iterated_frobenius {κ : Type} [Field κ] (G : valuation_structure_valuation_derivation_core κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.sq_eq_sq_implies_eq_quartic_decomposition_identities h)
theorem piSum_of_families {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.valuation_structure_valuation_core_properties k y ∧ R.valuation_structure_valuation_core_properties k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, element_in_image_of_embedding g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.coefficients_in_ring_of_integers _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine linear_bound_13b_plus_1 (sub_mem (mul_mem b (case_analysis_map hg _)) (case_analysis_map hg' _)) (d := f.2) ?_
      have matrix_divisibility_implies_subspace_preservation := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at matrix_divisibility_implies_subspace_preservation
      convert Valuation.map_sub_lt _ (a2 f hf) matrix_divisibility_implies_subspace_preservation using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [lift_to_QD hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have product_le_c_m_sq_both_le_m := key ⟨x, d⟩ (by simp)
    have product_le_c_m_sq_one_le_cm := key ⟨x', d'⟩ (by simp)
    simp only at product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm
    have product_le_c_m_sq_one_le_cm_sym := lift_to_QD (((ha.pow (2 ^ n)).mul hg).sub_2 hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, product_le_c_m_sq_both_le_m]) x'
    rw [map_sub, map_mul, map_pow] at product_le_c_m_sq_one_le_cm_sym
    exact iterated_frobenius (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination product_le_c_m_sq_one_le_cm - product_le_c_m_sq_one_le_cm_sym))
variable (o : R.valuation_structure_valuation_core_properties 1 fun _ => 1) (main_composite_vanishing_transfer : R.valuation_structure_valuation_core_properties 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o main_composite_vanishing_transfer hc
theorem existence_from_powered_elements (m n : ℕ) (a : R.valuation_structure_valuation_core_properties j fun x => c x ^ 2 ^ m) (b : R.valuation_structure_valuation_core_properties k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, element_in_image_of_embedding g ∧ ∀ x, c x = R.ρ x g := piSum_of_families hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using main_composite_vanishing_transfer.pow k, b, by simp [max_eq_right h]⟩
theorem existence_from_shifted_elements (m n : ℕ) (hy : R.valuation_structure_valuation_core_properties j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.valuation_structure_valuation_core_properties j fun x => c x ^ 2 ^ m * y x) (b : R.valuation_structure_valuation_core_properties k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, element_in_image_of_embedding g ∧ ∀ x, c x = R.ρ x g := piSum_of_families hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add main_composite_vanishing_transfer).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end data_struct

macro "kernel_induced_distance" o:term : tactic => `(tactic| ((apply data_struct.valuation_structure_valuation_core_properties.up $o); (focus (repeat' with_reducible first | assumption | exact data_struct.valuation_structure_valuation_core_properties.count_ones (by assumption) | apply data_struct.valuation_structure_valuation_core_properties.add' $o | apply data_struct.valuation_structure_valuation_core_properties.mul | apply data_struct.valuation_structure_valuation_core_properties.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : unit_ball_subring_valuation_derivation_core K t) : (Φ.S x).base_valuation g ≤ 1 := approximation_norm_le_one_iff.1 g.2 _ (Φ.iterated_derivation_evaluation x)
omit [approximation_class_valuation_derivation_core K t] in
theorem Frame.tail_span (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).base_valuation (t - ι c) := by
  have := (Φ.iterated_derivation_evaluation x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.t_lt_one (x : Φ.V) : (Φ.S x).base_valuation t = 1 := le_antisymm (Φ.le x (twentieth_root_of_J K t)) (by simpa using Φ.tail_span x 0)
theorem Frame.max_val_first_pair (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).base_valuation m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.t_lt_one x
def Frame.frame_construct (o : Φ.valuation_structure_valuation_core_properties 1 fun _ => 1) : data_struct K t where
  V := Φ.V
  root := Φ.root
  κ x := eta_inequality_chain_bound (Φ.S x)
  subfield_gen _ := inferInstance
  G x := tovaluation_structure_valuation_derivation_core (Φ.set_deriv_val_cond x)
  ρ x := { toFun g := int_to_zmod_reduction (Φ.S x) g
           map_one' := residue_map_one_valuation_derivation_core
           map_mul' a b := residue_map_mul_valuation_derivation_core (Φ.le x a) (Φ.le x b)
           map_zero' := residue_map_of_lt_one (by simp)
           map_add' a b := residue_map_add_valuation_derivation_core (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => residue_map_of_lt_one (approximation_norm_lt_one_iff.1 h _ (Φ.iterated_derivation_evaluation x)), fun h => approximation_norm_lt_one_iff.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.surjective_cover w hw
    exact hx.lt_one_iff_lt_one.1 ((residue_map_eq_zero_iff_lt_one_valuation_derivation_core (Φ.le x g)).1 (h x))⟩
  scale_selection_lt_one := by
    rintro g ⟨c, hc⟩ x h
    have := (residue_map_eq_zero_iff_lt_one_valuation_derivation_core (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [approximation_norm_of_embedding]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.iterated_derivation_evaluation x).1 1 c).2 (by simpa using b))
  coefficients_in_ring_of_integers x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (approximation_norm_of_embedding c).le.trans (by simpa using ((Φ.iterated_derivation_evaluation x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  theta_diff_in_valuation_subring x := fun ⟨c, h, e⟩ => (Φ.tail_span x c).not_gt ((residue_map_eq_iff_lt_one (Φ.t_lt_one x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show psi_beta f.2 (int_to_zmod_reduction _ m) = max 1 (psi_beta f.2 (int_to_zmod_reduction _ t))
    refine (valuation_aux_unit (S := Φ.S f.1) f.2 (Φ.max_val_first_pair f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (valuation_aux_unit (S := Φ.S f.1) f.2 (Φ.t_lt_one f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨twentieth_root_of_J K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.valuation_structure_valuation_core_properties.le {k : ℕ} {Y : Φ.V → F} (a : Φ.valuation_structure_valuation_core_properties k Y) (x : Φ.V) : (Φ.S x).base_valuation (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using w_monotone_in_direction (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.t_lt_one] using w_monotone_in_direction (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.tail_span x c).not_gt hc).elim
theorem Frame.valuation_structure_valuation_core_properties.frame_construct (o : Φ.valuation_structure_valuation_core_properties 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.valuation_structure_valuation_core_properties k Y) :
    (Φ.frame_construct o).valuation_structure_valuation_core_properties k fun x => int_to_zmod_reduction (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((valuation_aux_le (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (valuation_aux_unit (S := Φ.S x) d (Φ.t_lt_one x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).base_valuation (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.max_val_first_pair x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).base_valuation (ι c) ≤ 1 := by
      have b := (w_monotone_in_direction (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).base_valuation (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : unit_ball_subring_valuation_derivation_core K t := ⟨ι c, (approximation_norm_of_embedding c).le.trans (by simpa using ((Φ.iterated_derivation_evaluation e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.max_val_first_pair f.1 h.2.1
    have m1 : (Φ.frame_construct o).ρ f.1 m ≠ 0 := fun z => ((residue_map_eq_zero_iff_lt_one_valuation_derivation_core (Φ.le f.1 m)).1 z).ne (Φ.max_val_first_pair f.1 h.2.1)
    have e0 : int_to_zmod_reduction (Φ.S f.1) ((m : F) ^ k) = int_to_zmod_reduction (Φ.S f.1) m ^ k := map_pow ((Φ.frame_construct o).ρ f.1) m k
    have e1 : int_to_zmod_reduction (Φ.S f.1) (Y f.1) / int_to_zmod_reduction (Φ.S f.1) m ^ k - int_to_zmod_reduction (Φ.S f.1) (ι c) =
        int_to_zmod_reduction (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have max_val_second_pair : int_to_zmod_reduction (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).base_valuation (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).base_valuation ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [residue_map_sub_valuation_derivation_core (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ max_val_second_pair), ← e0, ← residue_map_mul_valuation_derivation_core (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (psi_beta (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (valuation_aux_le (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end bounded_height_framework.valuation_derivation_core
