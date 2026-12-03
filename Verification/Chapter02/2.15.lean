import Thesis

/-! Proposition 2.15 · proved

Manuscript proof: 03_multiple_schur_series.tex, lines 250–252

For all nonempty labelled skew diagrams and any commutative associative bilinear letter product, the two actual horizontal and vertical attachments partition the product's packed fillings by the weak or strict inequality between the ranks of the touching cells.
-/

#check Thesis.Tableaux.Attachments.topRight
#print axioms Thesis.Tableaux.Attachments.topRight
#check Thesis.Tableaux.Attachments.bottomLeft
#print axioms Thesis.Tableaux.Attachments.bottomLeft
#check Thesis.Tableaux.Attachments.attachmentCells
#print axioms Thesis.Tableaux.Attachments.attachmentCells
#check Thesis.Tableaux.Attachments.split_attachments
#print axioms Thesis.Tableaux.Attachments.split_attachments
#check Thesis.Tableaux.Attachments.linearization_two_attachments
#print axioms Thesis.Tableaux.Attachments.linearization_two_attachments
