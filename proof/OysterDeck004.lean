import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck004OKc576 : Span terminate 576 600:=spanProof terminate 576 24 (by decide +kernel)
theorem OysterDeck004OKc600 : Span terminate 600 624:=spanProof terminate 600 24 (by decide +kernel)
theorem OysterDeck004OKc624 : Span terminate 624 648:=spanProof terminate 624 24 (by decide +kernel)
theorem OysterDeck004OKc648 : Span terminate 648 672:=spanProof terminate 648 24 (by decide +kernel)
theorem OysterDeck004OKc672 : Span terminate 672 696:=spanProof terminate 672 24 (by decide +kernel)
theorem OysterDeck004OKc696 : Span terminate 696 720:=spanProof terminate 696 24 (by decide +kernel)
theorem OysterDeck004OK : Span terminate 576 720:=(spanJoin (spanJoin OysterDeck004OKc576 (spanJoin OysterDeck004OKc600 OysterDeck004OKc624)) (spanJoin OysterDeck004OKc648 (spanJoin OysterDeck004OKc672 OysterDeck004OKc696)))
end K3.Oyster
